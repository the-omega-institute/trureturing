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
                Blocks(Paragraph(Text("Characters of exact depth contribute their conductor exponent with the corresponding multiplicity. Lower filtration segments instead count group order minus one with a geometric segment length. The two sums, their closed form, and relative telescoping agree at every depth. A separate residue-ring statement identifies the golden anti-unit power test with the Fibonacci recurrence, and the reflection action on an odd cyclic set has one fixed point. Local and global class field theory are written suppliers of the layers and filtration, rather than conclusions of this integer formalization."))), DescribeRole.Theorem))));
}
