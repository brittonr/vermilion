# Typed Lattice DAG: Vermilion Rust <-> Lean IR Drift & Proof Seam Audit
#   ir-schema-drift -> lean-seam-audit -> vstd-fleet-index
#
# Validate:  lattice import --check workflows/vein-audit.ncl
# Import:    lattice import workflows/vein-audit.ncl
# Run:       lattice run vermilion-vein-audit --allow-local-effects \
#              --env VEIN_BIN="vein" --env AUDIT_OUT="target/vein-audit"
let Port = { id | Number, label | String, type_tag | String } in
let Node = {
  id | Number,
  label | String,
  x | Number,
  y | Number,
  input_ports | Array Port,
  output_ports | Array Port,
} in
let Edge = { source | Number, target | Number } in
let EnvVar = { key | String, value | String } in
let SecretEnvVar = {
  name | String,
  provider | String,
  key | String,
  field | Array String,
} in
let NodeConfig = {
  node_id | Number,
  kind | String,
  command | String,
  cwd | Array String,
  env | Array EnvVar,
  secret_env | Array SecretEnvVar,
  http_method | String,
  url | String,
  headers | Array EnvVar,
  body | Array String,
  file_operation | String,
  file_path | String,
  file_content | Array String,
  overwrite | Bool,
  allowed_roots | Array String,
  timeout_secs | Number,
  pipe_stdin | Bool,
} in
let Meta = {
  name | String,
  description | String,
  created | String,
  modified | String,
} in
let Workflow = {
  meta | Meta,
  nodes | Array Node,
  edges | Array Edge,
  configs | Array NodeConfig,
} in

let audit_env = [
  { key = "VEIN_BIN", value = "vein" },
  { key = "AUDIT_OUT", value = "target/vein-audit" },
] in

let shell_node = fun n name =>
  {
    id = n,
    label = name,
    x = (n - 1) * 260,
    y = 0,
    input_ports = [{ id = 10 * n, label = "stdin", type_tag = "string" }],
    output_ports = [
      { id = 10 * n + 1, label = "stdout", type_tag = "string" },
      { id = 10 * n + 2, label = "stderr", type_tag = "string" },
      { id = 10 * n + 3, label = "exit", type_tag = "exitcode" },
    ],
  }
in
let chain = fun from to => { source = 10 * from + 1, target = 10 * to } in
let shell_config = fun n timeout script =>
  {
    node_id = n,
    kind = "shell",
    command = script,
    cwd = [],
    env = audit_env,
    secret_env = [],
    http_method = "",
    url = "",
    headers = [],
    body = [],
    file_operation = "",
    file_path = "",
    file_content = [],
    overwrite = false,
    allowed_roots = [],
    timeout_secs = timeout,
    pipe_stdin = n > 1,
  }
in

let ir_schema_drift = 1 in
let lean_seam_audit = 2 in
let vstd_fleet_index = 3 in

(
  {
    meta = {
      name = "vermilion-vein-audit",
      description = "Audit Vermilion's Rust <-> Lean IR boundary for schema/ADT drift, scan Lean modules for sub-block/tactic seams, and publish a Lean Vstd FleetLeafIndex.",
      created = "2026-12-13T19:56:00Z",
      modified = "2026-12-13T19:56:00Z",
    },
    nodes = [
      shell_node ir_schema_drift "ir-schema-drift",
      shell_node lean_seam_audit "lean-seam-audit",
      shell_node vstd_fleet_index "vstd-fleet-index",
    ],
    edges = [
      chain ir_schema_drift lean_seam_audit,
      chain lean_seam_audit vstd_fleet_index,
    ],
    configs = [
      shell_config ir_schema_drift 600 m%"
        set -eu
        mkdir -p "$AUDIT_OUT"
        "$VEIN_BIN" --json --check-schema-drift --exclude case-studies . > "$AUDIT_OUT/ir-schema-drift.json"
        printf 'ir_schema_drift=%s\n' "$AUDIT_OUT/ir-schema-drift.json"
      "%,
      shell_config lean_seam_audit 600 m%"
        set -eu
        mkdir -p "$AUDIT_OUT"
        "$VEIN_BIN" --json --lang lean --blocks --explain-diffs lean > "$AUDIT_OUT/lean-seams.json"
        printf 'lean_seams=%s\n' "$AUDIT_OUT/lean-seams.json"
      "%,
      shell_config vstd_fleet_index 600 m%"
        set -eu
        mkdir -p "$AUDIT_OUT"
        "$VEIN_BIN" --lang lean --build-fleet-index "$AUDIT_OUT/vermilion-lean-fleet.json" lean > /dev/null
        printf 'vstd_fleet_index=%s\n' "$AUDIT_OUT/vermilion-lean-fleet.json"
      "%,
    ],
  }
) | Workflow
