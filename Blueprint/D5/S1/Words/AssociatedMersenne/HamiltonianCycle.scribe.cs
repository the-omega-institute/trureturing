using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.AssociatedMersenne;

internal sealed class HamiltonianCycleDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/AssociatedMersenne/HamiltonianCycle.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Words/wei2024associatedmersenne");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The associated Mersenne graphs have no spanning simple cycle at any word length.",
        H("Hamiltonian cycles in associated Mersenne graphs"),
        Blocks(
            Node("amg-cycle-vertex", "Admissible labelled words", "Vertex", VertexFormula(),
                AssessedProvenance.FromLiterature(Source), DescribeRole.Definition,
                Paragraph(Text(
                    "The vertices are Boolean words on the labelled positions of Fin n. Each circular run "
                    + "of ones is followed by a strictly longer circular run of zeros. The all-zero word "
                    + "is included. At length zero the empty word is the sole vertex."))),
            Node("amg-cycle-graph", "The associated Mersenne graph", "graph", GraphFormula(),
                AssessedProvenance.FromLiterature(Source), DescribeRole.Definition,
                Paragraph(Text(
                    "Flipping a single Boolean coordinate is equivalent to changing the word at exactly "
                    + "one position. Both endpoints are admissible words. At length zero there is "
                    + "no coordinate to flip, so the graph has no edges."))),
            Describe.Lean(
                DescribeId.Create("amg-no-hamiltonian-cycle"),
                DeclarationHandle.Create(Prefix + "no_hamiltonian_cycle"),
                H("No Hamiltonian cycle at any word length"),
                StatementSource.FromAuthor(CycleFormula()),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "This answers the cycle clause of Wei and Yang's Question 6.1 in "
                        + "arXiv:2407.08237v1, Section 6, page 17. At every word length, the tail of "
                        + "any closed walk that is a simple cycle fails to visit every vertex "
                        + "exactly once.")),
                    Paragraph(Text(
                        "At length zero every closed walk is the length-zero walk at the empty "
                        + "word. A simple cycle has length at least three.")),
                    Paragraph(Text(
                        "At lengths one and two the zero word has degree zero. At lengths three and "
                        + "four a singleton word has degree one. Every vertex on a spanning simple "
                        + "cycle would have two distinct cycle neighbors.")),
                    Paragraph(Text(
                        "For larger lengths, let r be the integer part of (n minus 1) divided by 2. "
                        + "Each labelled length-r run has degree two by the one-run degree formula. "
                        + "Its two neighbors are the length-(r minus 1) runs obtained by deleting "
                        + "its endpoints. These neighbors alternate with the length-r runs to form "
                        + "a simple cycle of length 2n. The two incident edges at each long run "
                        + "are forced, and the two forced edges incident to each short run also "
                        + "exhaust its available cycle edges. The all-zero word lies outside this "
                        + "set, so the forced cycle cannot span the graph."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("wei-yang-2024-associated-mersenne-hamiltonian-cycle"),
                    ResolutionKind.Proved))),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, Formula formula,
        AssessedProvenance provenance, DescribeRole role, DocumentBlock prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.FromAuthor(formula), provenance, Blocks(prose), role);

    private static Formula VertexFormula()
    {
        var n = Id("n");
        var w = Id("w");
        var words = Seq(Call(Id("Fin"), n), Sp, To, Sp, Id("Bool"));
        var admissibleWords = Seq(OpenBrace, w, Colon, Sp, words, Sp, Mid, Sp,
            Call(Id("Admissible"), w), CloseBrace);
        return Disp(All("n", Id("Nat"), Eq(Call(Id("Vertex"), n), admissibleWords)));
    }

    private static Formula GraphFormula()
    {
        var n = Id("n");
        var u = Id("u");
        var v = Id("v");
        var i = Id("i");
        var vertex = Call(Id("Vertex"), n);
        var adjacency = Call(Member(Parens(Call(Id("graph"), n)), "Adj"), u, v);
        var flipped = Call(Member(Id("CircularWords"), "flip"), Member(u, "val"), i);
        var flipExists = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("i"),
            Call(Id("Fin"), n), Eq(flipped, Member(v, "val")));
        return Disp(All("n", Id("Nat"), All("u", vertex, All("v", vertex,
            new Formula.Logic(adjacency, FormulaLogicOperator.Iff, Parens(flipExists))))));
    }

    private static Formula CycleFormula()
    {
        var n = Id("n");
        var v = Id("v");
        var p = Id("p");
        var walk = Call(Member(Parens(Call(Id("graph"), n)), "Walk"), v, v);
        var obstruction = Implies(Member(p, "IsCycle"),
            new Formula.Not(Member(Member(p, "tail"), "IsHamiltonian")));
        return Disp(All("n", Id("Nat"),
            All("v", Call(Id("Vertex"), n), All("p", walk, obstruction))));
    }

    private static Formula Id(string name) => F.Id(name);
    private static Formula Member(Formula owner, string name) => Seq(owner, Dot, Id(name));
    private static Formula Parens(Formula body) => Seq(Open, body, Close);
    private static Formula Call(Formula fn, params Formula[] args) => new Formula.Apply(fn, [.. args]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Eq(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Implies(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Implies, b);
}
