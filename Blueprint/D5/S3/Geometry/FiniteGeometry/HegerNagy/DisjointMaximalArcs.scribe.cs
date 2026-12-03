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
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/LinearAlgebra/hegernagy2025avoidingsecants")),
                Blocks(Paragraph(Text("Write the field order as 2^m. At m=4 a projectivity separates two copies of a 52-point arc. For 5≤m≤15 use the checked binary translation data. For m≥16 the character-sum estimate supplies translation data uniformly. Each arc has 3q+4 points and meets every line in zero or four points."))),
                DescribeRole.Theorem))));

    private static Formula Named(string name) => Seq(Operatorname, Grp(FormulaDsl.Id(name)));
    private static Formula App(Formula f, params Formula[] args) => new Formula.Apply(f, [.. args]);
    private static Formula Statement()
    {
        Formula f = FormulaDsl.Id("F");
        Formula q = FormulaDsl.Id("q");
        Formula a = FormulaDsl.Id("A");
        Formula b = FormulaDsl.Id("B");
        Formula plane = App(Named("PG"), D(2), f);
        Formula isArc(Formula s) => App(Named("MaximalFourArc"), s);
        return Seq(Forall, Sp, f, Sp, InMacro, Sp, Named("FiniteFields"), Comma, Sp,
            q, Sp, Eq, Sp, Bar, f, Bar, Sp, Land, Sp, App(Named("Even"), q),
            Sp, Land, Sp, q, Sp, Ge, Sp, D(1, 6), Sp, Rightarrow, Sp, Exists, Sp, a, Comma, b,
            Sp, Subseteq, Sp, plane, Comma, Sp, isArc(a), Sp, Land, Sp, isArc(b),
            Sp, Land, Sp, App(Named("Disjoint"), a, b));
    }
}
