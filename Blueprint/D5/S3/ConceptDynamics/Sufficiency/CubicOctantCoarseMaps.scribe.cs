using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Sufficiency;

internal sealed class CubicOctantCoarseMapsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/ConceptDynamics/Sufficiency/CubicOctantCoarseMaps.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cube rotations and locality classify the coarse maps of binary linear voxel updates.",
        H("Cubic Octant Coarse Maps"),
        Blocks(Describe.Lean(
            DescribeId.Create("cubic-octant-coarse-map-classification"),
            DeclarationHandle.Create(Prefix + "realizable_iff"),
            H("Zero, identity and the antipodal pullback"),
            StatementSource.FromAuthor(Classification()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Each voxel is indexed by two triples of bits, its octant j and its "
                        + "internal location u. The block index identifies the eight internal "
                        + "triples with the eight coordinates of a binary block. A signed axis "
                        + "permutation r has determinant one when its axis-permutation sign "
                        + "equals its reversal parity. It acts on both triples by the same "
                        + "coordinate permutation and bit complement. Its fine pullback "
                        + "R takes a voxel array x to the array with value x(r(j), r(u)).")),
                Paragraph(Text(
                    "Q takes either the nonzero test or the all-ones test in each octant. "
                        + "The theorem quantifies over either choice, every natural radius d, "
                        + "and every function g on the eight Boolean summary bits. T is a "
                        + "binary linear endomorphism of the voxel array. Local means that "
                        + "agreement on the input blocks within Hamming distance d of an "
                        + "output octant implies equality of that whole output block. A "
                        + "complements every coordinate of an octant, and g may pull back "
                        + "the summary along A.")),
                Paragraph(Text(
                    "A full or zero fine block realizes any summary bit. The descended map "
                        + "therefore inherits equivariance. Each coarse row is zero or a copy. "
                        + "By transitivity, either all rows are zero or the copies form an "
                        + "equivariant input selector. The three-cycle of coordinate axes "
                        + "fixes the base octant and only its antipode as a second possible "
                        + "selector image. Transport determines the other rows.")),
                Paragraph(Text(
                    "The zero input and a state occupied only in the opposite octant agree "
                        + "inside every radius below three at the base. Their opposite-octant "
                        + "bits differ, so the antipodal pullback requires radius at least "
                        + "three. Central voxel inversion commutes with every rotation and "
                        + "attains radius three. The zero and identity voxel maps attain "
                        + "radius zero."))),
            DescribeRole.Theorem))));

    private static Formula Apply(Formula f, params Formula[] arguments) =>
        new Formula.Apply(f, [.. arguments]);

    private static Formula EqOf(Formula lhs, Formula rhs) => Seq(lhs, Sp, Eq, Sp, rhs);

    private static Formula Compose(Formula lhs, Formula rhs) => Seq(lhs, Sp, Circ, Sp, rhs);

    private static Formula Classification()
    {
        Formula update = F.Id("T");
        Formula coarse = F.Id("g");
        Formula readout = F.Id("Q");
        Formula rotation = F.Id("R");
        Formula radius = F.Id("d");
        Formula b = F.Id("b");
        Formula local = Apply(Seq(Operatorname, Grp(F.Id("Local"))), radius, update);
        return Disp(new Formula.Aligned([
            Seq(Open, Exists, Sp, update, Comma, Sp, local, Sp, Land, Sp,
                EqOf(Compose(readout, update), Compose(coarse, readout)), Sp, Land, Sp),
            Seq(Open, Forall, Sp, rotation, Comma, Sp,
                EqOf(Compose(update, rotation), Compose(rotation, update)), Close, Close),
            Seq(Leftrightarrow, Sp, EqOf(coarse, D(0)), Sp, Lor, Sp,
                EqOf(coarse, Seq(Operatorname, Grp(F.Id("id")))), Sp, Lor, Sp,
                Open, D(3), Sp, Le, Sp, radius, Sp, Land, Sp,
                EqOf(coarse, Seq(Open, b, Sp, Mapsto, Sp, Compose(b, F.Id("A")), Close)), Close),
        ]));
    }
}
