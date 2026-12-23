using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class PositiveTriangleSpinFieldDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/PositiveTriangleSpinField.";
    private const string Source =
        "https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7392356016";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three real vectors give an exact directed Hamilton product. For three rational vectors "
            + "with nonzero determinant and strictly positive pairwise inner products, their three "
            + "pair-norm radicals generate the least real intermediate field for the projective coefficients.",
        H("Projective spin coefficients of a positive triangle"),
        Blocks(
            Paragraph(Text("Write A=a·a, B=b·b, C=c·c, u=a·b, v=b·c, w=c·a and "
                + "D=det[a,b,c], with the vectors as rows. For the edge from x to y the quaternion "
                + "factor has scalar part √((x·x)(y·y))+x·y and vector part x×y. The boundary Q "
                + "follows a to b, b to c and c to a, so the first edge acts on the right.")),
            Describe.Lean(
                DescribeId.Create("directed-hamilton-boundary"),
                DeclarationHandle.Create(Module + "boundary_eq"),
                H("Exact directed Hamilton product"),
                StatementSource.FromAuthor(Disp(HamiltonIdentity())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The identity holds for arbitrary real three-vectors. All square roots "
                        + "are the nonnegative real roots. The vector coordinate of the representative "
                        + "is D times the initial vector a, and the full product includes the scalar "
                        + "factor 2√(BC). One can derive the formula by writing each edge factor as "
                        + "the product of the two vertex norms minus the pure-quaternion product in "
                        + "reverse order, then using the squares and anticommutator of pure quaternions.")),
                    Paragraph(Text("For nonzero endpoints with strictly positive dot product, dividing "
                        + "the factor by the product of the endpoint norms gives "
                        + "(1+x̂·ŷ, x̂×ŷ), with unit directions x̂ and ŷ. This is the usual "
                        + "projective quaternion for the oriented short-edge rotation."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("positive-triangle-spin-field"),
                DeclarationHandle.Create(Module + "boundary_coefficients_iff"),
                H("Projective coefficient criterion"),
                StatementSource.FromAuthor(Disp(FieldCriterion())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The three vertices now have rational coordinates. The criterion "
                        + "holds for every intermediate field K of ℝ over ℚ. Cast the vertices to ℝ "
                        + "when forming Q. Require strictly positive edge dots and nonzero D. "
                        + "Projective representability means that Q is "
                        + "nonzero and that one common nonzero real multiplier makes all four "
                        + "Hamilton coordinates lie in K. Signed unit-spinor normalization is "
                        + "a separate coefficient question.")),
                    Paragraph(Text("Positivity gives nonzero vertices and a positive factor 2√(BC). "
                        + "Since D is nonzero, at least one coordinate of Da is a nonzero rational "
                        + "number. Its scaled value determines the projective multiplier in K "
                        + "after the common Hamilton factor has been removed. Thus the only "
                        + "remaining membership test is for the scalar coordinate.")),
                    Paragraph(Text("Subtract the rational shift vA from the scalar coordinate. The "
                        + "three remaining summands x=A√(BC), y=u√(AC), z=w√(AB) are positive. "
                        + "Each square is rational, and their product is A²BCuw. For s=x+y+z, "
                        + "the identity 2(s+xyz/x²)x=s²+x²−y²−z² recovers x inside K, since "
                        + "the denominator is positive. Apply the same identity cyclically and "
                        + "divide by the nonzero rational coefficients. This works for repeated "
                        + "and trivial square classes as well as distinct nontrivial ones.")),
                    Paragraph(Text("The smallest intermediate field admitting projective "
                        + "coefficients is the field over ℚ generated by √(AB), √(BC) "
                        + "and √(CA). The pair classes multiply to the trivial class because "
                        + "(AB)(BC)(CA)=(ABC)². The octant construction is from Omega Unification, "
                        + "intended Appendix G.8, with the integer edge-sum lab in Section 30.11. "
                        + Source))),
                DescribeRole.Theorem))));

    private static Formula Root(string product) => Seq(Sqrt, Grp(F.Id(product)));

    private static Formula HamiltonIdentity() => new Formula.Aligned([
        Seq(F.Id("Q"), Eq, Num(2), Root("BC"), Sp, Cdot, Sp,
            Open, F.Id("S"), Comma, Sp, F.Id("Da"), Close),
        Seq(F.Id("S"), Eq, F.Id("A"), Root("BC"), Plus, F.Id("u"), Root("AC"),
            Plus, F.Id("vA"), Plus, F.Id("w"), Root("AB"))
    ]);

    private static Formula Membership(Formula item) => Seq(item, Sp, InMacro, Sp, F.Id("K"));

    private static Formula FieldCriterion() => new Formula.Aligned([
        Seq(Forall, Sp, F.Id("K"), Colon, Sp,
            Call("IntermediateField", Seq(Mathbb, Grp(F.Id("Q"))), Seq(Mathbb, Grp(F.Id("R")))),
            Comma, Sp, Forall, Sp, F.Id("a"), Comma, F.Id("b"), Comma, F.Id("c"), Sp,
            InMacro, Sp, Seq(Mathbb, Grp(F.Id("Q")), Caret, Grp(Num(3))), Comma),
        Seq(F.Id("D"), Sp, Neq, Sp, Num(0), Sp, Land, Sp, F.Id("u"), Sp, Gt, Sp, Num(0),
            Sp, Land, Sp, F.Id("v"), Sp, Gt, Sp, Num(0), Sp, Land, Sp,
            F.Id("w"), Sp, Gt, Sp, Num(0), Sp, Implies),
        Seq(Open, Call("HasProjectiveCoefficients", F.Id("K"), F.Id("Q")), Sp, Iff, Sp,
            Membership(Root("AB")), Sp, Land, Sp,
            Membership(Root("BC")), Sp, Land, Sp, Membership(Root("CA")), Close)
    ]);
}
