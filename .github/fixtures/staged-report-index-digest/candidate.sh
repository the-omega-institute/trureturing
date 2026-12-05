profile="$GITHUB_WORKSPACE/release-workflow/Meta/staged-report-index-digest"
export MISE_CEILING_PATHS="$GITHUB_WORKSPACE/release-workflow/Meta"
mise trust "$profile/mise.toml"
mise -C "$profile" install http:trureturing-compiler-cache
mise -C "$profile" exec http:trureturing-compiler-cache -- \
  trureturing-compiler-publication report-index-digest "$RUNNER_TEMP/module-index.json" >> "$GITHUB_OUTPUT"
