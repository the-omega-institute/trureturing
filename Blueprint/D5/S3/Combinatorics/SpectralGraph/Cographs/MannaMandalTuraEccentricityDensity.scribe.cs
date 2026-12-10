using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Cographs;

internal sealed class MannaMandalTuraEccentricityDensityDocument : IScribeDocumentDefinition
{
    private const string Owner =
        "D5/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraEccentricityDensity.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/mannamandaltura2026cographeccentricity");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Common eccentricity eigenvalues of connected cographs are dense in (−4, −2).",
        H("Eccentricity eigenvalue density"),
        Blocks(
            Describe.Lean(DescribeId.Create("cograph-eccentricity-matrix"),
                DeclarationHandle.Create(Owner + "eccentricityMatrix"),
                H("The two eccentricity matrices"),
                StatementSource.FromAuthor(Disp(MatrixFormula())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Section 2 of the survey retains the shortest-path distance when it equals the maximum of the two vertex eccentricities. The Boolean false selects this rule. True selects the minimum rule used in the standard eccentricity matrix. The vertex eccentricity is the supremum of extended distances, and the entry uses the real shortest-path distance."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cograph-eccentricity-density-claim"),
                DeclarationHandle.Create(Owner + "claim"),
                H("Density in every strict subinterval"),
                StatementSource.FromAuthor(Disp(Eqn(Call("claim"), Par(ClaimFormula())))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Open Problem 14.3 asks for the sharp eigenvalue-free interval between −1−√2 and −2. For every strict subinterval of (−4, −2), the claim supplies a finite simple connected graph with no induced four-vertex path, a real eigenvalue strictly inside the subinterval and one nonzero real vector satisfying both matrix equations."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cograph-eccentricity-density-result"),
                DeclarationHandle.Create(Owner + "result"),
                H("Common eigenvalues in the negative band"),
                StatementSource.FromAuthor(Disp(ClaimFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let X be the join of a singleton with s isolated vertices and r disjoint edges. Join an outer singleton to two disjoint copies of X to form G. Disjoint union and addition of a universal vertex preserve the absence of an induced four-vertex path. The outer vertex makes G connected and has eccentricity one. Every vertex in either copy has eccentricity two, as witnessed by the opposite copy.")),
                    Paragraph(Text("Inside each copy the two eccentricity matrices have the same block 2(J−I−A(X)), and across the copies both have block 2J. The outer row has equal entries on both copies, zero in the maximum rule and one in the minimum rule. Thus on a vector with opposite copy coordinates and zero outer coordinate, both matrices act by −2(I+A(X)) on the first copy and its negative on the second.")),
                    Paragraph(Text("For a root x in (0,1) of f(x)=x²(x−1)+s(1−x)−2rx, the adjacency eigenvector on X has cell values x(x−1), x−1 and x at the inner singleton, isolates and edge endpoints. Its inner singleton value is nonzero. Given 0<c<d<1, put α=2c/(1−c) and β=2d/(1−d). Choose a positive integer r with r(β−α)>2 and s=floor(rα+1)+1. Then f(c)>0>f(d), giving a root strictly inside (c,d). With c=(−2−b)/2 and d=(−2−a)/2, the shared eigenvalue −2−2x is strictly inside (a,b).")),
                    Paragraph(Text("Since −4<−1−√2<−2, every nonempty open subinterval of the published band contains such an eigenvalue for the survey's maximum rule. The same graph and vector also settle the minimum-matrix version for general connected cographs."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("manna-mandal-tura-2026-cograph-eccentricity-density"),
                    ResolutionKind.Proved)))));

    private static Formula R() => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula Symbol(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula App(Formula fn, params Formula[] args) =>
        new Formula.Apply(fn, [.. args]);
    private static Formula Call(string name, params Formula[] args) =>
        args.Length == 0 ? Symbol(name) : App(Symbol(name), args);
    private static Formula Qualified(string owner, string name, params Formula[] args) =>
        App(Seq(Symbol(owner), Dot, Symbol(name)), args);
    private static Formula Par(Formula body) => Seq(Open, body, Close);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Ex(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Eqn(Formula x, Formula y) =>
        new Formula.Relation(x, FormulaRelationOperator.Equal, y);
    private static Formula Lt(Formula x, Formula y) =>
        new Formula.Relation(x, FormulaRelationOperator.LessThan, y);
    private static Formula And(Formula x, Formula y) =>
        new Formula.Logic(Par(x), FormulaLogicOperator.And, Par(y));
    private static Formula Imp(Formula x, Formula y) =>
        new Formula.Logic(Par(x), FormulaLogicOperator.Implies, Par(y));

    private static Formula MatrixFormula()
    {
        Formula V = F.Id("V"), G = F.Id("G"), m = F.Id("m"), u = F.Id("u"), v = F.Id("v");
        Formula d = Par(Seq(Qualified("SimpleGraph", "dist", G, u, v), Colon, Sp, Call("ENat")));
        Formula rule = App(Call("ite", Eqn(m, Call("true")), Call("min"), Call("max")),
            Qualified("SimpleGraph", "eccent", G, u), Qualified("SimpleGraph", "eccent", G, v));
        Formula entry = Call("ite", Eqn(d, rule), Call("distanceMatrix", G, u, v), D(0));
        return All("V", Call("Type"), All("m", Call("Bool"), All("G", Call("SimpleGraph", V),
            All("u", V, All("v", V, Eqn(Call("eccentricityMatrix", m, G, u, v), entry))))));
    }

    private static Formula ClaimFormula()
    {
        Formula a = F.Id("a"), b = F.Id("b"), V = F.Id("V"), G = F.Id("G");
        Formula finite = F.Id("finite"), lam = F.Id("lambda"), v = F.Id("v");
        Formula scalar = Qualified("HSMul", "hSMul", lam, v);
        Formula Eigen(string rule) => Eqn(Qualified("Matrix", "mulVec",
            Call("eccentricityMatrix", Call(rule), G), v), scalar);
        Formula eqs = Par(Seq(F.Id("letI"), Sp, Colon, Eq, Sp, finite, Semi, Sp,
            And(Eigen("false"), Eigen("true"))));
        Formula result = And(Qualified("SimpleGraph", "Connected", G),
            And(Call("P4Free", G), And(Lt(a, lam), And(Lt(lam, b),
                And(Seq(v, Sp, Neq, Sp, D(0)), eqs)))));
        return All("a", R(), All("b", R(),
            Imp(Lt(Seq(Minus, D(4)), a), Imp(Lt(a, b), Imp(Lt(b, Seq(Minus, D(2))),
                Ex("V", Call("Type"), Ex("finite", Call("Fintype", V),
                    Ex("G", Call("SimpleGraph", V), Ex("lambda", R(),
                        Ex("v", Seq(V, Sp, To, Sp, R()), result))))))))));
    }
}
