using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class BiTagMacroSimulationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Computability/WordNetwork/BiTagMacroSimulation";

    private static DocumentBlock Result(string id, string name, string title, string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{name}"),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(proof))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The six-state machine preserves continuing bi-tag steps and complete terminal observations.",
        H("Source steps and observations on the six-state machine"),
        Blocks(
            Result("source-continuation", "source_continuation", "Execute any continuing source step",
                "A leading letter uses its near or far row according to the actual "
                + "tape representation. A leading working tag selects its actual production and "
                + "applies it to the suffix. Each case reaches the given continuing source result "
                + "in a positive finite number of machine moves. No fuel at or below that number "
                + "can give a halt. The admitted domain has at least two tags."),
            Result("machine-halt-payload", "machine_halt_payload", "Decode any machine halt from synchronization",
                "A halt at an arbitrary fuel must occur after each continuing synchronized segment. "
                + "At the terminal source branch determinism identifies the complete physical tape. "
                + "The source produces the tag and all suffix letters and the actual tape decodes to them."),
            Result("source-observation", "source_observation_iff", "Preserve and reflect the terminal payload",
                "For a continuing source step, consume a positive prefix on the reference machine. "
                + "Any reference halt must occur after this prefix, so its remaining fuel is smaller. "
                + "At the source halt, the fixed decoder reads the terminal tag and all suffix letters. "
                + "Any larger fuel preserves the same complete halting tape."),
            Result("load-observation", "encoded_load_observation_iff", "Observe the same payload after word loading",
                "The original admitted loader supplies the synchronized configuration. The compiled "
                + "word network preserves both the true decision and the decoded payload at the exact "
                + "fuel of the reference run."),
            Result("encoded-halt-payload", "encoded_halt_payload", "Every returned word tape decodes",
                "Every halt of the actual compiled loader comes from an original machine halt at the "
                + "same fuel. Decoding the complete word tape yields the source terminal observation."))));
}
