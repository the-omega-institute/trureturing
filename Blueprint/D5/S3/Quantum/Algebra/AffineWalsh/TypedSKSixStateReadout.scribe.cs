using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class TypedSKSixStateReadoutDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateReadout.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The fixed six-state table and its circuit return the bounded checker's complete result.",
        H("The bounded checker on the six-state tape"),
        Blocks(
            Theorem("circuit_eq_table", "The two controllers give the same observation",
                "The checker syntax and the submitted source fuel determine the same starting "
                + "configuration for both controllers. At every outer fuel they agree, including "
                + "exhaustion and the entire tape at a halt."),
            Theorem("halt_reads", "Decode the source result from the terminal tape",
                "Every actual halt of either controller has decision true and a complete tape "
                + "whose numerical value encodes the bounded source observation. The inverse "
                + "frame map returns the entire error or both the decision and its bits."),
            Theorem("first_budget_spec", "Find the first sufficient outer fuel",
                "A search through successive outer fuels terminates because the submitted "
                + "source computation has a finite budget and hence a value. Earlier budgets "
                + "are exhausted. At the first successful budget both controllers have the "
                + "same actual terminal tape, which gives the bounded observation."),
            Theorem("checker_total_readout", "Recover the unbounded checker classification",
                "For each bit string there is a source budget large enough for the original "
                + "checker to finish. The six-state observations then give the same accepted "
                + "type, rejected frame or malformed frame as the original checker."))));

    private static DocumentBlock Theorem(string name, string title, string prose) =>
        Describe.Lean(
            DescribeId.Create(name.Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
