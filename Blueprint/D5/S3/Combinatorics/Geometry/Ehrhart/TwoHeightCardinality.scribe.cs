using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.Ehrhart;

internal sealed class TwoHeightCardinalityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Coordinate fibers bound the order of a finite group with two positive heights.",
        H("The order of a finite group with two heights"),
        Blocks(Describe.Lean(
            DescribeId.Create("card-le-fourteen-of-two-heights"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Geometry/Ehrhart/TwoHeightCardinality.card_le_fourteen_of_two_heights"),
            H("A linear bound in the number of elements of upper height"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Let G be a finite abelian group with a finite family of coordinate homomorphisms into additive groups. Suppose a natural-valued height vanishes at zero and takes one of the values k and 2k at every nonzero element, where k is positive. For each element, require the sum of its height and its inverse's height to equal the number of nonzero coordinates. If b is the number of elements of height 2k and b is at least two, then the order of G is at most 14 times b plus 14.")),
                Paragraph(Text("For a weight of sum zero, each coordinate contributes the negative of the sum of squared weights aggregated over its fibers. Centering an integer weight by multiplying by the group order and subtracting its total gives a quadratic upper bound with integer coefficients. Weighting zero and the support of the symmetrized upper-height indicator gives the order bound for b at least three. When b equals two and that support has four elements, the sum of the two upper-height elements gives additional edges for the quadratic estimate."))),
            DescribeRole.Theorem))));
}
