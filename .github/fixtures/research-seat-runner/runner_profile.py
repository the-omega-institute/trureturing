from pathlib import Path

component = "http:consensus-rnd-seat-runner"
releases = {
    "58": ("451eee00c3212a0f419dc4dc33d642735ec1b10c",
           "792905c70e125df1bc16d3cf2c4801641aa913dc93e7fa8d80a567d10bebe98d"),
    "57": ("da1de240915586a3cff90acd1e240d0c10459088",
           "9b7b50799d30dd4b94d59eeee549f132a4d2af304c5f20f3b90f0deb7ebb4815"),
}

def profile(version):
    revision, digest = releases[version]
    return f'''# Source {revision}
[tools."{component}"]
version = "1.0.0-beta.{version}"
strip_components = 1
bin_path = "skills/sshx/scripts"
url = "https://github.com/ChronoAIProject/consensus-rnd/archive/{revision}.tar.gz"
checksum = "sha256:{digest}"
'''
if __name__ == "__main__":
    for version in releases:
        selected = Path(__file__).resolve().parent / ("profile-" + version)
        selected.mkdir(exist_ok=True)
        (selected / "mise.toml").write_text(profile(version))
