using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class OctantSlotSymmetryDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/OctantSlotSymmetry.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "When can a coordinate permutation of the four-child mesh act on the endpoints of its addresses?",
        H("Coordinate permutations of octant addresses"),
        Blocks(
            Paragraph(Text("An address word records at each stage the central child or one of "
                + "three corners labeled in cyclic coordinate order. Coordinate permutations fix the "
                + "central symbol and act on each corner label. To relate these words to the geometric "
                + "subdivision, start with the three labeled coordinate vertices. In a central child "
                + "label each midpoint by the missing vertex label. In a corner child keep its "
                + "vertex label and give each midpoint the label of the other endpoint of its edge. "
                + "Both rules commute with coordinate relabeling at every stage. The Lean results "
                + "below start from the resulting symbolic action on digits. The arrows of a pair groupoid "
                + "are ordered pairs of objects. A simultaneous relabeling preserves composition, "
                + "and exchanging endpoints reverses it. The question is whether the word addresses "
                + "can be identified with these arrows equivariantly.")),
            Describe.Lean(
                DescribeId.Create("octant-two-digit-encoder"),
                DeclarationHandle.Create(Module + "encode"),
                H("The two-digit involution"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Write * for the center. All four equal pairs are fixed. "
                    + "For cyclic corners i,j,k interchange (*,i) with (j,k), and interchange "
                    + "(i,*) with (k,j). This accounts for all sixteen pairs. The same table decodes "
                    + "an address."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("octant-even-address-equivariance"),
                DeclarationHandle.Create(Module + "evenEncoder_natural"),
                H("Concatenating two-digit blocks"),
                StatementSource.FromAuthor(Disp(Equal(
                    Call("E", Call("g", F.Id("w"))),
                    Call("A", F.Id("g"), Call("E", F.Id("w")))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For any index set I, encode each of its pairs of digits. Collect "
                        + "the first outputs into one string indexed by I and the second outputs "
                        + "into another. This is a bijection E. For any permutation g of the three "
                        + "corners and any input w, encoding after g gives the same result as "
                        + "applying g to the endpoint strings of E(w), then exchanging them if "
                        + "g reverses the cyclic order. In the displayed equality A denotes this "
                        + "action. A permutation reverses order precisely when the image of 1 is "
                        + "not the successor of the image of 0, with corner labels modulo three.")),
                    Paragraph(Text("An even permutation preserves the cyclic order in the block "
                        + "table. An odd permutation reverses it and exchanges the two outputs. "
                        + "Applying the block identity in each coordinate proves the result. For "
                        + "k consecutive blocks this addresses the faces at depth 2k by ordered "
                        + "pairs of words on k four-valued symbols. There are 4^k objects."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("octant-square-address-cardinality"),
                DeclarationHandle.Create(Module + "card_objects_mod_three"),
                H("The rotation obstruction at odd depth"),
                StatementSource.FromAuthor(Disp(Equal(Call("mod", Call("card", F.Id("Y")), Num(3)), Num(1)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let I be any index set and Y any finite object set. Suppose a "
                        + "bijection from I-indexed digit words to Y × Y carries cyclic rotation of "
                        + "each digit to application of one map s to both endpoints. Then the "
                        + "cardinality of Y is congruent to one modulo three. No order or "
                        + "invertibility hypothesis on s is required.")),
                    Paragraph(Text("The all-center word is the unique fixed word. Its image supplies "
                        + "a fixed object. For every fixed object y, the diagonal arrow (y,y) is "
                        + "fixed and therefore has that word as its preimage. Thus s fixes exactly "
                        + "one object. Three rotations act trivially, so applying this fact to "
                        + "diagonal arrows yields s cubed equal to the identity. The fixed-point "
                        + "congruence for a prime-power root of the identity gives the result. "
                        + "At depth L there are 2^L objects, which has residue two at odd L. "
                        + "At depth three an order-dividing-three action on eight objects has "
                        + "two, five, or eight fixed objects, giving four, twenty-five or sixty-four "
                        + "fixed arrows in place of the single all-center face."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("octant-literal-transpose-obstruction"),
                DeclarationHandle.Create(Module + "literal_transpose_obstruction"),
                H("Prescribing a literal transpose"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Suppose there is at least one digit position, and reflection "
                    + "fixing corner zero is represented by a literal endpoint swap. No cyclic "
                    + "coordinate rotation can then act by a simultaneous endpoint map, even "
                    + "when that map may be followed by a swap. Indeed, the literal swap commutes "
                    + "with every such operation. Thus the word rotation and reflection would "
                    + "commute. On the constant corner-zero word they give opposite nonzero "
                    + "corners in the two orders."))),
                DescribeRole.Theorem))));
}
