using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.TriangleFactors;

internal sealed class MagyarMartinTriangleFactorsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/TriangleFactors/MagyarMartinTriangleFactors.";
    private static readonly LibraryNoteRef MagyarMartin =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/magyarmartin2002tripartite");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Triangle factors in consecutive blow-ups need not descend to the original graph.",
        H("Magyar–Martin Conjecture 5.1"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("magyar-martin-triangle-factor"), DeclarationHandle.Create(Prefix + "HasTriangleFactor"),
                H("Triangle factor"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(MagyarMartin),
                Blocks(Paragraph(Text(
                    "A finite family of three-vertex cliques covers each vertex in exactly one member."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("magyar-martin-blow-up"), DeclarationHandle.Create(Prefix + "blowUp"),
                H("Uniform blow-up"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(MagyarMartin),
                Blocks(Paragraph(Text(
                    "Vertices are pairs of an original vertex and a clone index in Fin t. "
                    + "Pulling adjacency back along the first projection gives all edges between clones of "
                    + "adjacent vertices and keeps the clones of any one vertex independent."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("magyar-martin-claim"), DeclarationHandle.Create(Prefix + "claim"),
                H("Consecutive blow-up descent"),
                StatementSource.FromAuthor(Disp(new Formula.Logic(
                    F.Id("claim"), FormulaLogicOperator.Iff, ClaimBody()))),
                AssessedProvenance.FromLiterature(MagyarMartin),
                Blocks(Paragraph(Text(
                    "Conjecture 5.1 on printed page 21 asks whether every finite graph with triangle factors "
                    + "in the t- and (t + 1)-clone blow-ups also has a triangle factor. Fin n labels an "
                    + "arbitrary finite vertex set. The conjecture requires t to be positive."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("magyar-martin-balanced-counterexample"),
                DeclarationHandle.Create(Prefix + "balancedCounterexample"),
                H("Balanced tripartite counterexample"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(MagyarMartin),
                Blocks(
                    Paragraph(Text(
                        "Use three hubs indexed by k in Fin 3. For each block size m in {2, 3}, take "
                        + "m left rows and m right rows, each with one vertex at each position k. "
                        + "Each row is a triangle. The spoke at (m, i, k) joins hub k, position k in "
                        + "left row i, and position k in right row i + k modulo m. These triples "
                        + "supply all edges of the graph. The hub, left and right vertices at position k "
                        + "have colors k, k + 1 and k + 2 modulo 3. Each color fiber has 11 vertices "
                        + "and is independent. The minimum number of neighbors in another part is two.")),
                    Paragraph(Text(
                        "In the t-clone blow-up for t = 2 or 3, take the spokes of block t, "
                        + "using clone i at the hub and clone zero at both peripheral vertices. "
                        + "The index shift permutes the right rows at each position. Cover each remaining "
                        + "clone of the peripheral vertices by a row triangle at its clone index. "
                        + "These are partitions into 22 and 33 triangles, respectively.")),
                    Paragraph(Text(
                        "In the base graph, a triangle through hub zero picks a spoke in some left row i. "
                        + "That row triangle is excluded, so position one in row i forces its spoke. "
                        + "This excludes right row i + 1 and forces the spoke at position zero of that "
                        + "right row. That distinct spoke would cover hub zero again."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("magyar-martin-refutation"), DeclarationHandle.Create(Prefix + "result"),
                H("Refutation at two clones"),
                StatementSource.FromAuthor(Disp(new Formula.Not(ClaimBody()))),
                AssessedProvenance.FromRepo(MagyarMartin),
                Blocks(Paragraph(Text(
                    "Substitute the 33-vertex graph and t = 2. Both blow-up factors exist, whereas "
                    + "the base factor would cover hub zero twice. The same graph refutes the descent "
                    + "claim restricted to balanced tripartite graphs. Its minimum of two neighbors "
                    + "in another part lies below the eight required by the degree condition of "
                    + "Theorem 1.2 for parts of size 11."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("magyar-martin-consecutive-blow-up-triangle-factors"), ResolutionKind.Refuted))),
        []));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula ForAll(string variable, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(variable), type, body);

    private static Formula ClaimBody()
    {
        Formula naturals = Seq(Mathbb, Grp(F.Id("N")));
        Formula graph = F.Id("G");
        Formula t = F.Id("t");
        Formula next = Seq(t, Plus, D(1));
        Formula positive = new Formula.Relation(D(0), FormulaRelationOperator.LessThan, t);
        Formula factors = new Formula.Logic(
            Call("TF", Call("blowUp", graph, t)), FormulaLogicOperator.And, Call("TF", Call("blowUp", graph, next)));
        Formula descent = new Formula.Logic(factors, FormulaLogicOperator.Implies, Call("TF", graph));
        return ForAll("n", naturals, ForAll("G", Call("SimpleGraph", Call("Fin", F.Id("n"))),
            ForAll("t", naturals, new Formula.Logic(positive, FormulaLogicOperator.Implies, descent))));
    }
}
