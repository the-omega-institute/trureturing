using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry.HegerNagy;

internal sealed class DisjointMaximalArcsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every Desarguesian projective plane of even order at least 16 contains two disjoint maximal degree-four arcs.",
        H("Héger–Nagy Conjecture 4.5"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("disjointmaximalarcs-conjecture45"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/DisjointMaximalArcs.conjecture45"),
                H("Two disjoint maximal arcs in every even order"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("FiniteFields"), Comma, Sp,
                    Parenthesized(Seq(App(Named("Even"), App(Named("natCard"), V("F"))), Sp, Land, Sp, D(1,
                    6), Le, Sp, App(Named("natCard"), V("F")))), Sp, Rightarrow, Sp, Parenthesized(Seq(Exists,
                    Sp, V("A"), Comma, Sp, V("B"), Subseteq, Sp, App(V("PG"), D(2), App(Named("natCard"),
                    V("F"))), Comma, Sp, App(Named("ncard"), V("A")), Eq, D(3), Cdot, Sp,
                    App(Named("natCard"), V("F")), Plus, D(4), Sp, Land, Sp, App(Named("ncard"), V("B")), Eq,
                    D(3), Cdot, Sp, App(Named("natCard"), V("F")), Plus, D(4), Sp, Land, Sp,
                    App(Named("Disjoint"), V("A"), V("B")), Sp, Land, Sp, Parenthesized(Seq(Forall, Sp,
                    V("L"), InMacro, Sp, App(Named("Subspaces"), V("F"), Seq(V("F"), Caret, Grp(D(3)))),
                    Comma, Sp, App(Named("finrank"), V("F"), V("L")), Eq, D(2), Sp, Rightarrow, Sp,
                    Parenthesized(Seq(App(Named("ncard"), App(Named("inter"), V("A"), App(V("PG"), V("F"),
                    V("L")))), InMacro, Sp, OpenBrace, D(0), Comma, Sp, D(4), CloseBrace, Sp, Land, Sp,
                    App(Named("ncard"), App(Named("inter"), V("B"), App(V("PG"), V("F"), V("L")))), InMacro,
                    Sp, OpenBrace, D(0), Comma, Sp, D(4), CloseBrace))))))))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/LinearAlgebra/hegernagy2025avoidingsecants")),
                Blocks(Paragraph(Text("For q equal to the natural cardinality of the finite field F, PG(2,q) is the Desarguesian plane of one-dimensional F-subspaces of F³. For each rank-two F-subspace L, PG(F,L) is the set of points contained in L. ncard is ordinary finite cardinality here. At order 16 a projectivity separates two 52-point arcs. Héger and Nagy credit the order-16 existence result to Hamilton, Stoichev and Tonchev. The proof uses checked binary translation data for exponents 5 through 15 and the uniform character-sum estimate for exponents at least 16."))),
                DescribeRole.Theorem))));

    private static Formula V(string name) => FormulaDsl.Id(name);
    private static Formula Named(string name) => Seq(Operatorname, Grp(V(name)));
    private static Formula App(Formula function, params Formula[] arguments) => new Formula.Apply(function, [.. arguments]);
    private static Formula Parenthesized(Formula body) => Seq(Open, body, Close);
}
