using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ZeroDivisor;

internal sealed class DJSNaturalCompressionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/ZeroDivisor/DJSNaturalCompression.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Semigroups/duricjevdenicstopar2018compression");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Natural zero-product compression on finite unital rings refines association by units on both sides.",
        H("Natural zero-product compression of finite rings"),
        Blocks(
            Describe.Lean(DescribeId.Create("finite-zero-product-compression"),
                DeclarationHandle.Create(Prefix + "FiniteZeroProductCompression"),
                H("Finite zero-product compression"),
                StatementSource.FromAuthor(Disp(Seq(AtUniverse("FiniteZeroProductCompression"),
                    Sp, Colon, Sp, StructureUniverse()))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "A compression assigns a setoid to every finite unital ring in a fixed universe, "
                    + "including the zero ring. Every unital ring homomorphism between such rings "
                    + "preserves the equivalence. Replacing either or both factors by equivalent "
                    + "representatives preserves whether their ordered product is zero."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("quotient-digraph-functor"),
                DeclarationHandle.Create(Prefix + "QuotientDigraphFunctor"),
                H("Quotient digraph functor"),
                StatementSource.FromAuthor(Disp(FunctorType())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Given a family of setoids on the finite unital rings in a fixed universe, the "
                    + "functor of Proposition 2.3 has the quotient classes as vertices. An edge from "
                    + "the class of a to the class of b exists exactly when the ordered product ab "
                    + "is zero, including when the two classes coincide. Each unital ring homomorphism "
                    + "sends the class of a to the class of its image. These vertex maps preserve edges "
                    + "and respect identity and composition."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("paper-functor-to-compression"),
                DeclarationHandle.Create(Prefix + "toCompression"),
                H("Compression induced by the quotient digraph functor"),
                StatementSource.FromAuthor(Disp(Seq(AtUniverse("toCompression"), Sp, Colon, Sp,
                    Forall, Sp, OpenBrace, F.Id("rel"), Sp, Colon, Sp, RelationType(), CloseBrace, Comma, Sp,
                    Functor(F.Id("rel")), Sp, To, Sp, AtUniverse("FiniteZeroProductCompression")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The construction keeps the given family of setoids. A vertex map carries equal "
                    + "classes to equal classes, and its formula on representatives gives preservation "
                    + "of the equivalence by the underlying ring homomorphism. Equal classes in each "
                    + "factor give the same ordered adjacency, and the exact zero-product rule then "
                    + "gives the required equivalence of zero products."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("natural-compression"),
                DeclarationHandle.Create(Prefix + "exists_units_of_equivalent"),
                H("Question 2.4 on all finite unital rings"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Question 2.4 asks, “Does the conclusion of Proposition 2.3 hold for any finite "
                        + "unital ring A?” The functor in that proposition induces a compression by the "
                        + "construction above. Equal quotient classes imply equivalent representatives, "
                        + "so the theorem gives a right unit and a left unit relating them in any finite "
                        + "unital ring.")),
                    Paragraph(Text(
                        "If a point lies outside an additive subgroup of a finite abelian group, "
                        + "a cyclic coordinate of the quotient detects the point. A suitable multiple "
                        + "of a preimage of the coordinate generator has the same cyclic order in the "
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

    private static Formula Name(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula AtUniverse(string name) =>
        Seq(Name(name), Dot, OpenBrace, F.Id("u"), CloseBrace);

    private static Formula RingUniverse() => Seq(Name("Type"), Sp, F.Id("u"));

    private static Formula StructureUniverse() =>
        Seq(Name("Type"), Sp, Open, F.Id("u"), Sp, Plus, Sp, D(1), Close);

    private static Formula Functor(Formula relation) =>
        Seq(AtUniverse("QuotientDigraphFunctor"), Open, relation, Close);

    private static Formula FunctorType() =>
        Seq(AtUniverse("QuotientDigraphFunctor"), Sp, Colon, Sp,
            Open, RelationType(), Close, Sp, To, Sp, StructureUniverse());

    private static Formula RelationType()
    {
        var ring = F.Id("R");
        return Seq(Forall, Sp, Open, ring, Sp, Colon, Sp, RingUniverse(),
            Close, Sp, OpenBracket, Name("Ring"), Sp, ring, CloseBracket, Sp,
            OpenBracket, Name("Finite"), Sp, ring, CloseBracket, Comma, Sp, Name("Setoid"), Sp, ring);
    }

    private static Formula Coerce(Formula value, Formula type) =>
        Seq(Open, value, Sp, Colon, Sp, type, Close);

    private static Formula Statement()
    {
        var family = F.Id("C");
        var ring = F.Id("A");
        var a = F.Id("a");
        var b = F.Id("b");
        var rightUnit = F.Id("U");
        var leftUnit = F.Id("V");
        var compression = AtUniverse("FiniteZeroProductCompression");
        var ringClass = new Formula.FunctionCall(FormulaIdentifier.Create("Ring"), [ring]);
        var finiteClass = new Formula.FunctionCall(FormulaIdentifier.Create("Finite"), [ring]);
        var units = new Formula.FunctionCall(FormulaIdentifier.Create("Units"), [ring]);
        var rel = new Formula.FunctionCall(FormulaIdentifier.Create("rel"), [family, ring, a, b]);
        return Seq(Forall, Sp, Open, family, Colon, Sp, compression, Close, Sp,
            OpenBrace, ring, Colon, Sp, RingUniverse(), CloseBrace, Sp,
            OpenBracket, ringClass, CloseBracket, Sp, OpenBracket, finiteClass, CloseBracket, Sp,
            OpenBrace, a, Comma, Sp, b, Colon, Sp, ring, CloseBrace, Comma, Sp, rel, Sp, To, Sp,
            Exists, Sp, rightUnit, Comma, Sp, leftUnit, Colon, Sp, units, Comma, Sp,
            Equal(a, Multiply(b, Coerce(rightUnit, ring))), Sp, Land, Sp,
            Equal(a, Multiply(Coerce(leftUnit, ring), b)));
    }
}
