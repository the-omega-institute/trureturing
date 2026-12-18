using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class GoldenDiscriminantLadderDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The all-depth golden conductor and lower-different ladder",
        H("The all-depth golden conductor and lower-different ladder"), Blocks(
            Describe.Lean(DescribeId.Create("different-eq-conductors"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenDiscriminantLadder.different_eq_conductors"),
                H("The two integer calculations of the discriminant exponent agree"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Characters of exact depth contribute their conductor exponent with the corresponding multiplicity. Lower filtration segments instead count group order minus one with a geometric segment length. The two sums, their closed form, and relative telescoping agree at every depth. A separate theorem relates the golden anti-unit power test to the Fibonacci recurrence over a commutative ring with the stated root identities and an inverse of five. The arithmetic interpretation takes the layer and filtration sizes as inputs."))), DescribeRole.Theorem))));
}
