using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class GramOrientationCycleDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The signed cross-determinant cycle is visible in the marginal Grams",
        H("The signed cross-determinant cycle is visible in the marginal Grams"), Blocks(
            Describe.Lean(DescribeId.Create("cross-cycle-from-grams"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/GramOrientationCycle.cross_cycle_from_grams"),
                H("Three matched real sector Grams recover the signed product of cross determinants"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The adjugate of each actual input Gram is the outer product of its signed maximal-minor normal. Squaring one edge pairing gives a two-adjugate trace and loses its sign; multiplying all three pairings gives a three-adjugate trace that retains the signed cycle. This is a statement about the original matched columns and does not posit a fitted common output frame."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gram-only-directional-cycle-excluded"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/GramOrientationCycle.gram_only_directional_cycle_excluded"),
                H("Root-free marginal tests rule out a nonnegative cycle when all three directional gates require negative orientation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two-adjugate trace supplies the squared determinant in each directional threshold, including a negative threshold without squaring away its sign. If all three local gates must choose negative orientation but the three-adjugate trace is nonnegative, the three genuine cross tensors cannot pass simultaneously. The implication applies to the stated directional Bell inequalities; it does not make the common C3 chart universal or settle dimension-six mutually unbiased bases."))), DescribeRole.Theorem))));
}
