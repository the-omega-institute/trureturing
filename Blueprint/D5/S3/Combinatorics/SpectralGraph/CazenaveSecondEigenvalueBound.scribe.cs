using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph;

internal sealed class CazenaveSecondEigenvalueBoundDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The square of the second largest Laplacian eigenvalue is at least four times the second largest adjacency eigenvalue plus one.",
        H("Cazenave's second-eigenvalue inequality"),
        Blocks(Describe.Lean(
            DescribeId.Create("cazenave-second-eigenvalue-bound-result"),
            DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/CazenaveSecondEigenvalueBound.result"),
            H("Conjecture 6(ii)"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/Eigenstructure/cazenave2026spectralgraphconjectures")),
            Blocks(Paragraph(Text(
                "For a finite simple connected graph with at least two vertices, both spectra are ordinary real spectra in decreasing algebraic order with multiplicity. The positive and negative extrema of a signed adjacency eigenvector give disjoint stars whose leaf counts both bound the second adjacency eigenvalue. The integer leaf count strengthens the lower bound for the second Laplacian eigenvalue. For a second adjacency eigenvalue at most one, paths and a five-vertex tree give two-dimensional Laplacian Rayleigh bounds. The four-vertex path and cycle use an adjacency Rayleigh upper bound. Stars of order at least three attain equality. The two-vertex star has second adjacency eigenvalue minus one and second Laplacian eigenvalue zero, giving the strict inequality zero greater than minus three."))),
            DescribeRole.Theorem))));

    private static Formula V(string name) => F.Id(name);
    private static Formula C(string name) => new Formula.NamedConstant(FormulaIdentifier.Create(name));
    private static Formula Op(string name) => Seq(Operatorname, Grp(V(name)));
    private static Formula DotName(Formula value, string name) => Seq(value, Dot, Op(name));
    private static Formula App(Formula value, params Formula[] args) => new Formula.Apply(value, [.. args]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula Statement()
    {
        Formula order = Seq(V("n"), Plus, D(2));
        Formula graph = App(Op("SimpleGraph"), App(Op("Fin"), order));
        Formula adj = App(DotName(Op("CazenaveRandicSpectralBound"), "adjEig"), V("G"), D(1));
        Formula lap = App(DotName(Op("LinWangCaiBroomSpectralRatio"), "lapEig"), V("G"), D(1));
        Formula inequality = new Formula.Relation(
            Seq(D(4), Sp, Cdot, Sp, adj, Plus, D(1)), FormulaRelationOperator.LessThanOrEqual,
            new Formula.Power(Seq(Open, lap, Close), D(2)));
        return All("n", C("Nat"), All("G", graph,
            Seq(OpenBracket, App(Op("DecidableRel"), DotName(V("G"), "Adj")),
                CloseBracket, Sp,
                new Formula.Logic(DotName(V("G"), "Connected"), FormulaLogicOperator.Implies, inequality))));
    }
}
