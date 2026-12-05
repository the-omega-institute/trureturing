#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

/* The production service places this process in the observer before exec. */
int main(int argc, char **argv) {
    const int smoke = strcmp(getenv("SMOKE"), "true") == 0;
    if (argc != 12 + smoke || strcmp(argv[1], "round") ||
        strcmp(argv[2], "--area") || strcmp(argv[3], getenv("RUNNER_TEMP")) ||
        strcmp(argv[4], "--scope") || strcmp(argv[5], "218") ||
        strcmp(argv[6], "--repeat") || strcmp(argv[7], "0") ||
        strcmp(argv[8], "--evidence") || strcmp(argv[9], getenv("RUNNER_TEMP")) ||
        (smoke && strcmp(argv[10], "--local-only")) ||
        strcmp(argv[argc - 2], "--cgroup-parent")) return 31;

    if (getenv("RETURN_23")) return 23;
    /* The existing verifier checks our real cgroup and measures a child leaf. */
    execl("/usr/bin/python3", "python3", "-I", "-B", getenv("SERVICE_FILE"),
          "verify-attachment", "--cgroup-parent", argv[argc - 1], (char *)NULL);
    return 32;
}
