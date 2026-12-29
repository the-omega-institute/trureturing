using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;
internal sealed class KramersTripleVandermondeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "KramersTripleVandermonde", H("Signed profile discriminant of actual cyclic Kramers component arrays"), Blocks(
            Describe.Lean(DescribeId.Create("literal-component-vandermonde"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/KramersTripleVandermonde.literal_component_vandermonde"),
                H("Literal component Vandermonde is an exact cubic imaginary coefficient"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The protected cross autocorrelation of actual three-slot complex components vanishes. The Vandermonde of the three component squared norms then equals six times the signed real scale s times the imaginary part of the directed Fourier coefficient cubed, with the selected primitive cubic root fixed by coordinates (-1/2,s/2). The proof explicitly covers zero support without dividing by any zero product; the real scale is represented by its exact equation s squared equals three, not a numerical approximation."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("three-anchor-vandermonde"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/KramersTripleVandermonde.three_anchor_vandermonde"),
                H("Transported literal three-anchor profiles have equal signed discriminants"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Three actual cyclic component autocorrelations and the two stated complex mode-transport equalities imply equality of all three signed squared-norm profile Vandermondes. Those transport equations arise from the fixed-label symmetric real quaternionic Gram determinant tensor in the accompanying written proof; the native theorem does not assert the full tensor, common-Kramers physical ray lift, or global dimension-six quartet exclusion."))), DescribeRole.Theorem)
        )));
}
