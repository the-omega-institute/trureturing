using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyGraphs;

internal sealed class FokamSouopBitjokaDegreeForcingDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDegreeForcing.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/CayleyGrowth/fokamsouopbitjoka2026deficiency");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite family of integer relation lattices determines degree forcing above maximum degree plus two.",
        H("Degree forcing in finite abelian Cayley graphs"),
        Blocks(
            Definition("cayley-degree-pattern", "Pattern", "Generator slots and arc colors",
                "Index all d slots by Fin d. An involution on the slots records additive inverses. "
                + "Each arc is colored by a slot, and reversing an arc gives the inverse color. "
                + "A slot may be absent from the arc colors."),
            Definition("cayley-degree-relations", "relations", "Relation lattice",
                "In each connected component, choose a root and one walk from it to each vertex. "
                + "Write the vertex label as the sum of the coordinate vectors along the walk. "
                + "The relation lattice R is the integer span of the inverse-slot sums and, for each "
                + "arc, the head label minus the tail label minus the color vector."),
            Definition("cayley-degree-quotient", "Quotient", "Universal quotient",
                "The quotient Q is the integer lattice on the d slots modulo R. Project the coordinate "
                + "vectors and the walk labels to get the generators and provisional vertex labels."),
            Definition("cayley-degree-tests", "Passes", "Passing a pattern",
                "The slots are nonzero and pairwise distinct in Q. Within each component, distinct "
                + "vertices have distinct labels and the difference across a distinct nonadjacent pair "
                + "avoids every slot."),
            Definition("cayley-degree-extension", "HasExtension", "Connected finite extension",
                "A finite connected graph on at least N vertices contains F by an induced embedding "
                + "and admits an induced embedding into the Cayley graph of a finite abelian group. "
                + "Its connection set is symmetric and omits zero, and every host neighborhood has "
                + "exactly d vertices. This degree equals the size of the connection set."),
            Definition("cayley-degree-unbounded", "Unbounded", "Unbounded orders",
                "There is a connected finite extension for every lower bound N at the given degree."),
            Definition("cayley-degree-forces", "Forces", "Nontrivial degree forcing",
                "The degree is at least the maximum degree of F and a threshold N excludes all "
                + "connected finite extensions of order at least N at that degree."),
            Theorem("cayley-degree-infinite-criterion", "unbounded_iff_exists_infinite",
                "Unboundedness and infinite quotients", UnboundedCriterion(Call("Infinite", Call("Q", F.Id("p")))),
                Blocks(
                    Paragraph(Text("Let F be any finite simple graph and d any natural number. "
                        + "There are finitely many patterns because the slots and arcs are finite "
                        + "and the walks are fixed before the patterns are chosen. "
                        + "Write Q(p) for the quotient of pattern p, and R(p) for its relation lattice.")),
                    Paragraph(Text("A host labels all slots by its connection set and colors the arcs "
                        + "by the induced embedding. The slot map factors through the relation lattice. "
                        + "Telescoping along the chosen walks identifies the images of vertex labels "
                        + "with differences from the respective roots. The four tests follow from "
                        + "the host labels and the induced adjacency condition.")),
                    Paragraph(Text("After translating a vertex of the connected extension to zero, "
                        + "each vertex of the extension lies in the image of the quotient map. When that "
                        + "quotient is finite, its order bounds the order of the whole connected extension. "
                        + "The maximum of the finite pattern orders supplies a uniform bound if all "
                        + "passing quotients are finite.")),
                    Paragraph(Text("In an infinite passing quotient, translate the components successively. "
                        + "For each previously placed vertex and each vertex of the next component, "
                        + "zero and the slot values each forbid one translation. A choice outside the "
                        + "finite forbidden set gives a globally induced placement.")),
                    Paragraph(Text("Split the quotient into its free and finite torsion factors. "
                        + "Keep the torsion factor and reduce the free coordinates modulo a common "
                        + "integer greater than the target order and the absolute coordinates of the "
                        + "finitely many nonzero differences to be preserved. A nonzero free coordinate "
                        + "of any such vector survives, and a nonzero torsion coordinate survives unchanged. "
                        + "The finite image has at least the requested order. The slot images generate it, "
                        + "so the entire Cayley graph gives a connected finite extension. "
                        + "Isolated vertices are single components and the empty graph needs no translations.")))),
            Theorem("cayley-degree-rank-criterion", "unbounded_iff_exists_rank_lt",
                "Unboundedness and lattice rank",
                UnboundedCriterion(Seq(Rank(Call("R", F.Id("p"))), Sp, Lt, Sp, F.Id("d"))),
                Blocks(Paragraph(Text("The quotient of the free integer lattice on d slots is finite "
                    + "exactly when R has rank d. The separation tests are finitely many lattice "
                    + "membership tests on vectors and their differences.")))),
            Theorem("cayley-degree-classification", "result", "The single-degree criterion",
                SingleDegreeCriterion(),
                Blocks(
                    Paragraph(Text("At degree d + 1 take the product of the given host group with "
                        + "the cyclic group of order two. Keep the horizontal connection set and add "
                        + "the vertical involution. The zero layer is induced, so every connected "
                        + "extension available at degree d is still available at degree d + 1.")),
                    Paragraph(Text("Let d₀ be the maximum degree of F plus three. An unbounded "
                        + "family at d₀ rules out degree forcing at every degree at least d₀. "
                        + "If all passing relation lattices at d₀ have full rank, a uniform order "
                        + "threshold gives degree forcing there. The full-rank condition also holds "
                        + "when no pattern passes.")))))));

    private static Formula UnboundedCriterion(Formula test)
    {
        Formula graph = F.Id("F"), degree = F.Id("d"), pattern = F.Id("p");
        var witness = Bind(FormulaQuantifier.Exists, "p", Call("Pattern", graph, degree),
            Seq(Call("Passes", pattern), Sp, Land, Sp, test));
        return new Formula.Logic(Call("Unbounded", graph, degree), FormulaLogicOperator.Iff,
            Seq(Open, witness, Close));
    }

    private static Formula SingleDegreeCriterion()
    {
        Formula graph = F.Id("F"), degree = F.Id("d"), pattern = F.Id("p"), threshold = new Formula.Subscript(F.Id("d"), D(0));
        var forces = Bind(FormulaQuantifier.Exists, "d", Seq(Mathbb, Grp(F.Id("N"))),
            Seq(Call("maxDegree", graph), Sp, Plus, Sp, D(2), Sp, Lt, Sp, degree,
                Sp, Land, Sp, Call("Forces", graph, degree)));
        var fullRank = Bind(FormulaQuantifier.ForAll, "p", Call("Pattern", graph, threshold),
            Seq(Call("Passes", pattern), Sp, Rightarrow, Sp, Rank(Call("R", F.Id("p"))), Sp, Eq, Sp, threshold));
        return new Formula.Logic(Seq(Open, forces, Close), FormulaLogicOperator.Iff,
            Seq(Open, fullRank, Close));
    }

    private static Formula Rank(Formula lattice) => Call("rank", lattice);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);

    private static DocumentBlock Definition(string id, string name, string title, string text) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string title, Formula statement,
        BlockSequence prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(Source),
            prose, DescribeRole.Theorem);
}
