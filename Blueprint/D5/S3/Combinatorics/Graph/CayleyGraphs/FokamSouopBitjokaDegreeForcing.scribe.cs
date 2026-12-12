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
            Definition("cayley-degree-lattice", "Lattice", "Slot lattice",
                "The free integer lattice on the slots is the function space from Fin d to the integers."),
            Definition("cayley-degree-walk-sum", "walkSum", "Walk sum",
                "The empty walk has sum zero. Each step adds the coordinate unit vector for its arc color."),
            Definition("cayley-degree-relations", "relations", "Relation lattice",
                "Fix a root in each component and a walk from it to each vertex. The relation lattice R "
                + "is the integer span of the inverse-slot sums and, for each arc, the rooted walk sum "
                + "at the head minus the rooted walk sum at the tail minus the color vector."),
            Definition("cayley-degree-quotient", "Quotient", "Universal quotient",
                "The quotient Q is the slot lattice modulo R."),
            Definition("cayley-degree-slot", "slot", "Quotient slot",
                "The slot indexed by i is the image in Q of the coordinate unit vector at i."),
            Definition("cayley-degree-label", "label", "Quotient vertex label",
                "The label of a vertex is the image in Q of its rooted walk sum."),
            Definition("cayley-degree-tests", "Passes", "Passing a pattern",
                "The slots are nonzero and pairwise distinct in Q. Within each component, distinct "
                + "vertices have distinct labels and the difference across a distinct nonadjacent pair "
                + "avoids every slot."),
            Definition("cayley-degree-exact", "ExactDegree", "Exact Cayley degree",
                "For a finite set S in an additive abelian group, every neighborhood in the simple "
                + "additive Cayley graph on S has natural cardinality d."),
            Definition("cayley-degree-extension", "HasExtension", "Connected finite extension",
                "A finite connected simple graph on at least N vertices contains F by an induced embedding "
                + "and admits an induced embedding into the Cayley graph of a finite abelian group. "
                + "The host has exact degree d, and its connection set is symmetric and omits zero. "
                + "Under these conditions the degree equals the size of the connection set."),
            Definition("cayley-degree-unbounded", "Unbounded", "Unbounded orders",
                "There is a connected finite extension for every lower bound N at the given degree."),
            Definition("cayley-degree-forces", "Forces", "Nontrivial degree forcing",
                "The degree is at least the maximum degree of F and a threshold N excludes all "
                + "connected finite extensions of order at least N at that degree."),
            Theorem("cayley-degree-infinite-criterion", "unbounded_iff_exists_infinite",
                "Unboundedness and infinite quotients", UnboundedCriterion(Call("Infinite", Call("Q", F.Id("p")))),
                Blocks(
                    Paragraph(Text("There are finitely many patterns because the slots and arcs are finite.")),
                    Paragraph(Text("A host labels all slots by its connection set and colors the arcs "
                        + "by the induced embedding. The slot map factors through the relation lattice. "
                        + "Telescoping along the chosen walks identifies the images of vertex labels "
                        + "with differences from the respective roots. The four tests follow from "
                        + "the host labels and the induced adjacency condition.")),
                    Paragraph(Text("After translating a vertex of the connected extension to zero, "
                        + "each vertex of the extension lies in the image of the quotient map. When that "
                        + "quotient is finite, its order bounds the order of the whole connected extension. "
                        + "If every passing quotient is finite, take one plus the supremum of their "
                        + "orders as the exclusion threshold, with supremum zero when none passes.")),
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
                Blocks(Paragraph(Text("Mathlib's criterion for finite quotients of finite-rank free "
                    + "integer modules gives finiteness exactly when R has rank d. The separation "
                    + "tests are finitely many lattice membership tests on vectors and their differences.")))),
            Theorem("cayley-degree-classification", "result", "The single-degree criterion",
                SingleDegreeCriterion(),
                Blocks(
                    Paragraph(Text("At degree d + 1 take the product of the given host group with "
                        + "the cyclic group of order two. Keep the horizontal connection set and add "
                        + "the vertical involution. The zero layer is induced, so every connected "
                        + "extension available at degree d is still available at degree d + 1.")),
                    Paragraph(Text("Unbounded orders at maximum degree plus three rule out forcing "
                        + "at that degree and every higher degree. With bounded orders at that "
                        + "degree, the exclusion threshold gives forcing there."))),
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("fokam-souop-bitjoka-2026-degree-forcing-lattice"),
                    ResolutionKind.Proved)))));

    private static readonly Formula Naturals = Seq(Mathbb, Grp(F.Id("N")));

    private static Formula UnboundedCriterion(Formula test)
    {
        Formula graph = F.Id("F"), degree = F.Id("d"), pattern = F.Id("p");
        var witness = Bind(FormulaQuantifier.Exists, "p", Call("Pattern", graph, degree),
            Seq(Call("Passes", pattern), Sp, Land, Sp, test));
        var criterion = new Formula.Logic(Call("Unbounded", graph, degree), FormulaLogicOperator.Iff,
            Seq(Open, witness, Close));
        return ForSimpleGraphs(Instance("Finite", F.Id("V")),
            Bind(FormulaQuantifier.ForAll, "d", Naturals, Seq(Open, criterion, Close)));
    }

    private static Formula SingleDegreeCriterion()
    {
        Formula graph = F.Id("F"), degree = F.Id("d"), pattern = F.Id("p");
        var maximumDegree = Call("maxDegree", graph);
        var threshold = Seq(maximumDegree, Sp, Plus, Sp, D(3));
        var forces = Bind(FormulaQuantifier.Exists, "d", Naturals,
            Seq(maximumDegree, Sp, Plus, Sp, D(2), Sp, Lt, Sp, degree, Sp, Land, Sp, Call("Forces", graph, degree)));
        var fullRank = Bind(FormulaQuantifier.ForAll, "p", Call("Pattern", graph, threshold),
            Seq(Call("Passes", pattern), Sp, Rightarrow, Sp, Rank(Call("R", pattern)), Sp, Eq, Sp, threshold));
        var criterion = new Formula.Logic(Seq(Open, forces, Close), FormulaLogicOperator.Iff,
            Seq(Open, fullRank, Close));
        return ForSimpleGraphs(Seq(Instance("Fintype", F.Id("V")), Sp,
            Instance("DecidableRel", Call("Adj", graph))), Seq(Open, criterion, Close));
    }

    private static Formula ForSimpleGraphs(Formula instances, Formula statement) =>
        Bind(FormulaQuantifier.ForAll, "V", new Formula.Subscript(F.Id("Type"), F.Id("u")),
            Bind(FormulaQuantifier.ForAll, "F", Call("SimpleGraph", F.Id("V")), Seq(instances, Sp, statement)));

    private static Formula Instance(string name, Formula argument) =>
        Seq(OpenBracket, Call(name, argument), CloseBracket);

    private static Formula Rank(Formula lattice) => new Formula.Apply(
        new Formula.Subscript(Seq(Operatorname, Grp(F.Id("rank"))), Seq(Mathbb, Grp(F.Id("Z")))), [lattice]);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);

    private static DocumentBlock Definition(string id, string name, string title, string text) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string title, Formula statement,
        BlockSequence prose, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(Source),
            prose, DescribeRole.Theorem, resolution);
}
