using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Saturation;

internal sealed class DegreeBoundaryCounterexampleDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Saturation/DegreeBoundaryCounterexample.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/luczak2024strongbrandtthomasse");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A nine-vertex maximal triangle-free graph refutes Question 5.4 at the minimum degree boundary.",
        H("Łuczak–Polcyn–Reiher Question 5.4"),
        Blocks(
            Describe.Lean(DescribeId.Create("degree-boundary-claim"),
                DeclarationHandle.Create(Prefix + "claim"), H("Enlarged blow-up assertion"),
                StatementSource.FromAuthor(Disp(ClaimBody())),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Question 5.4 asks whether every maximal triangle-free graph with minimum degree at least n/3 and some degree strictly greater than n/3 is a blow-up of an Andrásfai or Vega graph. The formal claim allows every simple base graph of either family order. A blow-up is represented by a surjective map preserving and reflecting adjacency. The Andrásfai orders are 3i−1 for i at least one. A Vega graph adds six hexagon vertices and two outer vertices to an Andrásfai graph with i at least two, then deletes up to two specified vertices. Its order is 3i−1+8−μ−ν with μ and ν in {0,1}. For a base with n vertices, choose a bijection to Fin n, transport adjacency along its inverse, and compose the original quotient with the bijection. Surjectivity and the adjacency equivalence are preserved."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("degree-boundary-result"),
                DeclarationHandle.Create(Prefix + "result"), H("Refutation"),
                StatementSource.FromAuthor(Disp(Seq(Neg, Sp, Open, ClaimBody(), Close))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Brendan McKay’s Ramsey (3,5,9) catalogue, r35_9.g6, line 78 (graph6 H?qahro), contains this graph. The isomorphism sends vertices 0 through 8 to catalogue vertices (4,0,5,6,3,7,1,8,2). It also occurs as the induced subgraph obtained by deleting 7, 9 and 11 from the k=2 Cayley graph on Z/12Z with differences ±2 and ±3 in §5.1 of the source. The graph has the six-cycle on vertices 0 through 5, the path 6–7–8 and attachments 6–0, 6–3, 7–1, 7–4, 8–2, 8–5. Every distinct nonadjacent pair has a common neighbor and there are no triangles. Thus it is maximal triangle-free under edge inclusion. Its minimum degree is three and vertex 7 has degree four.")),
                    Paragraph(Text("All nine open neighborhoods differ. Equal images under a blow-up quotient would force equal neighborhoods, so the surjective quotient would be bijective. The base would have order nine. Nine is neither an Andrásfai order nor a Vega order, the latter being at least eleven. The graph therefore excludes even the enlarged class.")),
                    Paragraph(Text("The contribution is the use of this catalogued graph as a formally verified counterexample to Question 5.4. Literature priority for that use remains unverified."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("luczak-polcyn-reiher-question-5-4"),
                    ResolutionKind.Refuted)))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(new Formula.NamedConstant(FormulaIdentifier.Create(name)), [.. args]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Ex(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Imp(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Implies, b);

    private static Formula ClaimBody()
    {
        Formula n = F.Id("n"), g = F.Id("G"), v = F.Id("v");
        Formula vertices = Call("Fin", n);
        Formula minimum = new Formula.Relation(n, FormulaRelationOperator.LessThanOrEqual,
            Seq(D(3), Sp, Times, Sp, Call("minDegree", g)));
        Formula strict = Ex("v", vertices, new Formula.Relation(n, FormulaRelationOperator.LessThan,
            Seq(D(3), Sp, Times, Sp, Call("degree", g, v))));
        return All("n", Seq(Mathbb, Grp(F.Id("N"))),
            All("G", Call("SimpleGraph", vertices),
                Seq(OpenBracket, Call("DecidableRel", Call("Adj", g)), CloseBracket, Comma, Sp,
                    Imp(Call("MaximalTriangleFree", g), Imp(minimum, Imp(strict, Call("FamilyOrderBlowUp", g)))))));
    }
}
