using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ZeroDivisor;

internal sealed class DJSNaturalCompressionDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Semigroups/duricjevdenicstopar2018compression");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Natural zero-product compression on finite unital rings refines association by units on both sides.",
        H("Natural zero-product compression of finite rings"),
        Blocks(
            Describe.Lean(DescribeId.Create("natural-compression"),
                DeclarationHandle.Create(
                    "D5/S3/Combinatorics/Graph/ZeroDivisor/DJSNaturalCompression.exists_units_of_equivalent"),
                H("Question 2.4 on all finite unital rings"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Let C assign a setoid to every finite unital ring. The relation is preserved "
                        + "by every unital ring homomorphism between finite rings. Replacing both factors "
                        + "by equivalent representatives preserves whether their ordered product is zero. "
                        + "These two conditions give the functor of Proposition 2.3. Its vertices are "
                        + "classes, a directed edge is exactly a zero product of representatives, "
                        + "and a morphism acts on representatives by the ring homomorphism. "
                        + "The adjacency rule includes loops. Conversely, the exact adjacency rule and "
                        + "the representative formula for maps recover the two conditions on C.")),
                    Paragraph(Text(
                        "If a point lies outside an additive subgroup of a finite abelian group, "
                        + "a cyclic coordinate of the quotient detects the point. A preimage of the "
                        + "coordinate generator supplies an element of the same cyclic order in the "
                        + "original group. Composing the coordinate projection with this cyclic embedding "
                        + "gives an additive endomorphism that vanishes on the subgroup and detects the point.")),
                    Paragraph(Text(
                        "The left regular representation into the finite additive endomorphism ring "
                        + "compares endomorphisms vanishing on the principal right ideals. The right "
                        + "regular representation into the opposite ring compares those vanishing on "
                        + "the principal left ideals. The additive separation argument gives equality "
                        + "of each pair of ideals. Proposition 2.2 and its opposite-ring version "
                        + "give the passage from ideal equality to unit association. Here an idempotent "
                        + "power of a multiplier and its complementary idempotent give the unit "
                        + "explicitly, using both ideal equalities. The proof also applies to the zero ring."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("duric-jevdenic-stopar-question-24"), ResolutionKind.Proved)))));

    private static Formula Statement()
    {
        var family = F.Id("C");
        var ring = F.Id("A");
        var a = F.Id("a");
        var b = F.Id("b");
        var u = F.Id("u");
        var v = F.Id("v");
        var compression = Seq(Operatorname, Grp(F.Id("FiniteZeroProductCompression")));
        var type = Seq(Operatorname, Grp(F.Id("Type")));
        var ringClass = new Formula.FunctionCall(FormulaIdentifier.Create("Ring"), [ring]);
        var finiteClass = new Formula.FunctionCall(FormulaIdentifier.Create("Finite"), [ring]);
        var units = new Formula.FunctionCall(FormulaIdentifier.Create("Units"), [ring]);
        var rel = new Formula.FunctionCall(FormulaIdentifier.Create("rel"), [family, ring, a, b]);
        return Seq(Forall, Sp, Open, family, Colon, Sp, compression, Close, Sp,
            Open, ring, Colon, Sp, type, Close, Sp,
            OpenBracket, ringClass, CloseBracket, Sp, OpenBracket, finiteClass, CloseBracket, Sp,
            Open, a, Comma, Sp, b, Colon, Sp, ring, Close, Comma, Sp, rel, Sp, To, Sp,
            Exists, Sp, u, Comma, Sp, v, Colon, Sp, units, Comma, Sp,
            Equal(a, Multiply(b, u)), Sp, Land, Sp, Equal(a, Multiply(v, b)));
    }
}
