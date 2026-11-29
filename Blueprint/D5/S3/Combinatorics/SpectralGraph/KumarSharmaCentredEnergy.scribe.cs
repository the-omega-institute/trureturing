using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph;

internal sealed class KumarSharmaCentredEnergyDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/SpectralGraph/KumarSharmaCentredEnergy.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/kumarsharma2026localenergy");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Total centred deletion energy on regular connected graphs.",
        H("Kumar–Sharma equality for regular connected graphs"),
        Blocks(
            Node("nuclearNorm", "Nuclear norm of a real symmetric matrix",
                Seq(F.Id("N"), Open, F.Id("X"), Close, Eq, Sum, Underscore, Grp(F.Id("i")), Sp,
                    new Formula.Absolute(Seq(Lambda, Open, F.Id("i"), Close))),
                "The real eigenvalues are enumerated with their multiplicities.",
                DescribeRole.Definition),
            Node("centredMatrix", "Centred adjacency and degree mixture",
                Seq(F.Id("C"), Open, F.Id("G"), Close, Eq, Alpha, Sp, F.Id("D"), Sp, Plus,
                    Open, D(1), Minus, Alpha, Close, F.Id("A"), Sp, Minus,
                    Alpha, Seq(Frac, Grp(Seq(D(2), F.Id("m"))), Grp(F.Id("n"))), F.Id("I")),
                "Here D is the degree matrix, A is adjacency, and n and m count vertices and edges.",
                DescribeRole.Definition),
            Node("centredEnergy", "Centred energy",
                Seq(F.Id("E"), Open, F.Id("G"), Close, Eq, F.Id("N"), Open,
                    F.Id("C"), Open, F.Id("G"), Close, Close),
                "The energy is the nuclear norm of the centred matrix.", DescribeRole.Definition),
            Node("deleteVertex", "Induced vertex deletion",
                Seq(F.Id("G"), Minus, F.Id("v"), Eq, Call("induce", F.Id("G"),
                    Seq(Open, F.Id("V"), Minus, F.Id("v"), Close))),
                "The induced graph excludes the chosen vertex and retains all edges between the remaining vertices.",
                DescribeRole.Definition),
            Node("totalCentredDeletionEnergy", "Total centred deletion energy",
                Seq(Ell, Open, F.Id("G"), Close, Eq, Sum, Underscore, Grp(F.Id("v")), Sp,
                    Open, Call("E", F.Id("G")), Minus, Call("E", Seq(F.Id("G"), Minus, F.Id("v"))), Close),
                "Each retained graph uses its own edge count and order to compute its average degree.",
                DescribeRole.Definition),
            Node("result", "Equality occurs exactly at order two", Classification(),
                "The zero-extended deletion matrices sum to the source adjacency scaled by (n−2)(1−α). "
                    + "Equality forces its spectral sign to commute with each deletion matrix. The deletion row "
                    + "sums exclude zero eigenvalues and identify the single possible negative eigenvalue. "
                    + "The negative projector equations rule out induced three-vertex paths. Completeness and "
                    + "the eigenvalue −1 then exclude orders above two. At order two every deletion is a singleton.",
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("kumar-sharma-2026-total-centred-regular-equality"), ResolutionKind.Proved))),
        []));

    private static Formula Classification()
    {
        Formula v = F.Id("V"), g = F.Id("G"), r = F.Id("r"), a = Alpha;
        Formula order = Call("card", v);
        Formula equality = new Formula.Logic(
            new Formula.Relation(Call("totalCentredDeletionEnergy", g, a), FormulaRelationOperator.Equal,
                Seq(D(2), Sp, Call("centredEnergy", g, a))),
            FormulaLogicOperator.Iff, new Formula.Relation(order, FormulaRelationOperator.Equal, D(2)));
        Formula scope = Impl(new Formula.Relation(D(0), FormulaRelationOperator.LessThan, a),
            Impl(new Formula.Relation(a, FormulaRelationOperator.LessThan, D(1)),
                Impl(Call("Connected", g),
                    Impl(Call("IsRegularOfDegree", g, r),
                        Impl(new Formula.Relation(D(2), FormulaRelationOperator.LessThanOrEqual, order), equality)))));
        return All("V", F.Id("Type"), Instance(Call("Fintype", v), Instance(Call("DecidableEq", v),
            All("G", Call("SimpleGraph", v), Instance(Call("DecidableRel", Call("Adj", g)),
                All(Alpha, Seq(Mathbb, Grp(F.Id("R"))), All("r", Seq(Mathbb, Grp(F.Id("N"))), scope)))))));
    }

    private static Formula Impl(Formula condition, Formula body) =>
        new Formula.Logic(condition, FormulaLogicOperator.Implies, body);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula All(string name, Formula type, Formula body) =>
        All(F.Id(name), type, body);

    private static Formula All(Formula name, Formula type, Formula body) =>
        Seq(Forall, Sp, Open, name, Colon, type, Close, Comma, Sp, body);

    private static Formula Instance(Formula type, Formula body) =>
        Seq(OpenBracket, type, CloseBracket, Comma, Sp, body);

    private static DocumentBlock Node(string selector, string title, Formula formula,
        string prose, DescribeRole role, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("kumar-sharma-" + selector.ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + selector), H(title),
            StatementSource.FromAuthor(Disp(formula)),
            role == DescribeRole.Theorem ? AssessedProvenance.FromRepo(Source) :
                AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(prose))), role, resolution);
}
