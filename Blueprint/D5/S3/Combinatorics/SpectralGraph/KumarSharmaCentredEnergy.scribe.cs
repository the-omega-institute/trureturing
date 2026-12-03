using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph;

internal sealed class KumarSharmaCentredEnergyDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/SpectralGraph/KumarSharmaCentredEnergy.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/kumarsharma2026localenergy");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Total centred deletion energy on regular connected graphs.",
        H("Kumar–Sharma equality for regular connected graphs"),
        Blocks(
            Node("nuclearNorm", "Nuclear norm of a real symmetric matrix",
                NuclearNorm(),
                "The real eigenvalues are enumerated with their multiplicities.",
                DescribeRole.Definition),
            Node("centredMatrix", "Centred adjacency and degree mixture",
                CentredMatrix(),
                "The shift scales the identity matrix by the mixture parameter times the average degree. "
                    + "The average degree is twice the edge count divided by the vertex count in the reals, "
                    + "with Lean's division by zero giving zero.",
                DescribeRole.Definition),
            Node("centredEnergy", "Centred energy",
                CentredEnergy(),
                "The nuclear norm takes the Hermitian proof for the centred matrix.",
                DescribeRole.Definition),
            Node("deleteVertex", "Induced vertex deletion",
                VertexDeletion(),
                "The induced graph excludes the chosen vertex and retains all edges between the remaining vertices.",
                DescribeRole.Definition),
            Node("totalCentredDeletionEnergy", "Total centred deletion energy",
                TotalCentredDeletionEnergy(),
                "Each retained graph uses its own edge count and order to compute its average degree.",
                DescribeRole.Definition),
            Node("result", "Equality occurs exactly at order two", Classification(),
                "For a graph of order n, the zero-extended deletion matrices sum to the source adjacency "
                    + "scaled by (n−2)(1−α). "
                    + "Equality forces its spectral sign to commute with each deletion matrix. The deletion row "
                    + "sums exclude zero eigenvalues and identify the single possible negative eigenvalue. "
                    + "The negative projector equations rule out induced three-vertex paths. Completeness and "
                    + "the eigenvalue −1 then exclude orders above two. At order two every deletion is a singleton.",
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("kumar-sharma-2026-total-centred-regular-equality"), ResolutionKind.Proved))),
        []));

    private static Formula NuclearNorm()
    {
        Formula index = Iota, matrix = F.Id("X"), proof = F.Id("hX");
        Formula sum = SumOver("i", index, new Formula.Absolute(Call("eigenvalues", proof, F.Id("i"))));
        return All(index, F.Id("Type"), Instance(Call("Fintype", index), Instance(Call("DecidableEq", index),
            All("X", Call("Matrix", index, index, Real()), All("hX", Call("IsHermitian", matrix),
                Equal(Call("nuclearNorm", proof), sum))))));
    }

    private static Formula CentredMatrix()
    {
        Formula g = F.Id("G"), a = Alpha;
        Formula mixture = Seq(a, Sp, Cdot, Sp, Call("degMatrix", g, Real()), Sp, Plus, Sp,
            Open, D(1), Minus, a, Close, Sp, Cdot, Sp, Call("adjMatrix", g, Real()), Sp, Minus, Sp,
            Open, a, Sp, Cdot, Sp, Call("averageDegree", g), Close, Sp, Cdot, Sp, D(1));
        return FiniteGraph(All(a, Real(), Equal(Call("centredMatrix", g, a), mixture)));
    }

    private static Formula CentredEnergy()
    {
        Formula g = F.Id("G"), a = Alpha;
        Formula proof = new Formula.Apply(
            Seq(Operatorname, Grp(F.Id("centredMatrix"), Underscore, Grp(F.Id("hermitian")))), [g, a]);
        return FiniteGraph(All(a, Real(), Equal(Call("centredEnergy", g, a), Call("nuclearNorm", proof))));
    }

    private static Formula VertexDeletion()
    {
        Formula vertices = F.Id("V"), g = F.Id("G"), v = F.Id("v"), u = F.Id("u");
        Formula retained = Seq(OpenBrace, Sp, u, Sp, InMacro, Sp, vertices, Sp, Mid, Sp,
            new Formula.Relation(u, FormulaRelationOperator.NotEqual, v), Sp, CloseBrace);
        return All("V", F.Id("Type"), All("G", Call("SimpleGraph", vertices), All("v", vertices,
            Equal(Call("deleteVertex", g, v), Call("induce", g, retained)))));
    }

    private static Formula TotalCentredDeletionEnergy()
    {
        Formula g = F.Id("G"), a = Alpha, v = F.Id("v");
        Formula sum = SumOver("v", F.Id("V"), Seq(Open, Call("centredEnergy", g, a), Sp, Minus, Sp,
            Call("centredEnergy", Call("deleteVertex", g, v), a), Close));
        return FiniteGraph(All(a, Real(), Equal(Call("totalCentredDeletionEnergy", g, a), sum)));
    }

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
        return FiniteGraph(All(a, Real(), All("r", Seq(Mathbb, Grp(F.Id("N"))), scope)));
    }

    private static Formula Impl(Formula condition, Formula body) =>
        new Formula.Logic(condition, FormulaLogicOperator.Implies, body);

    private static Formula FiniteGraph(Formula body) =>
        All("V", F.Id("Type"), Instance(Call("Fintype", F.Id("V")),
            Instance(Call("DecidableEq", F.Id("V")),
                All("G", Call("SimpleGraph", F.Id("V")),
                    Instance(Call("DecidableRel", Call("Adj", F.Id("G"))), body)))));

    private static Formula Real() => Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);

    private static Formula SumOver(string name, Formula type, Formula body) =>
        Seq(new Formula.Subscript(Sum, Seq(F.Id(name), Sp, Colon, Sp, type)), Sp, body);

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
