using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.FullSpark;

internal sealed class BlockCriterionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/FullSpark/BlockCriterion.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A disjoint-block boundary criterion for selecting rows of a finite graph.",
        H("Disjoint blocks and row selection"),
        Blocks(
            Definition("closed-row", "Allowed row positions", "closedRow",
                ClosedRowDefinition(),
                "The closed neighborhood of a vertex consists of the vertex and its neighbors. "
                + "It is the set of positions permitted in that row of a matrix with the graph pattern."),
            Definition("closed-rows", "Closed neighborhood of a set", "closedRows",
                ClosedRowsDefinition(),
                "The closed neighborhood of a vertex set is the union of the closed neighborhoods "
                + "of its members."),
            Definition("admissible-rows", "Admissible row set", "AdmissibleRows",
                AdmissibleRowsDefinition(),
                "A row set is admissible at k if each nonempty subset J has at least k plus "
                + "the size of J vertices in its closed neighborhood."),
            Definition("block-inequalities", "Disjoint-block inequalities", "BlockInequalities",
                BlockInequalitiesDefinition(),
                "For every family of t pairwise disjoint nonempty vertex sets with t at least two, "
                + "the sum of their boundary sizes is at least k(t−1). The boundary size of a "
                + "block is its closed neighborhood size minus its own size."),
            Describe.Lean(DescribeId.Create("block-inequalities-iff-admissible-rows"),
                DeclarationHandle.Create(Owner + "block_inequalities_iff_admissible_rows"),
                H("Equivalence under the global degree bound"),
                StatementSource.FromAuthor(RowCriterion()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let G be a finite simple graph on n vertices and let k be a "
                        + "natural number no greater than the degree of every vertex. The two "
                        + "conditions in the display are equivalent.")),
                    Paragraph(Text("Given an admissible row set, each block's boundary plus the "
                        + "number of its unselected vertices is at least k. For a block meeting "
                        + "the selection, apply the neighborhood surplus to the intersection. "
                        + "Otherwise apply the degree bound to one vertex of the block. Summing "
                        + "over the disjoint blocks charges at most k unselected vertices.")),
                    Paragraph(Text("Conversely, choose a largest admissible row set. A tight "
                        + "nonempty subset has neighborhood size equal to its size plus k. "
                        + "Neighborhood submodularity forces intersecting tight sets to have "
                        + "tight union, so maximal tight sets are pairwise disjoint. An "
                        + "unselected vertex cannot be added. Its singleton meets the degree "
                        + "bound, so a violated neighborhood inequality must expose a nonempty "
                        + "tight subset whose neighborhood already contains that vertex's "
                        + "closed neighborhood.")),
                    Paragraph(Text("Assign each unselected vertex to one such maximal tight "
                        + "set and enlarge each set by its assigned vertices. The blocks stay "
                        + "disjoint and their neighborhoods stay fixed. Each boundary becomes "
                        + "k minus the number assigned to that block. The block inequality "
                        + "therefore bounds the total unselected count by k. For zero or one "
                        + "block the same bound follows from the nonnegative boundaries."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("closed-row-card"),
                DeclarationHandle.Create(Owner + "closedRow_card"), H("Size of a closed row"),
                StatementSource.FromAuthor(ClosedRowCard()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The closed row contains the neighbors and one additional "
                    + "position for the diagonal."))),
                DescribeRole.Theorem))));

    private static Formula ClosedRowDefinition()
    {
        Formula g = F.Id("G"), vertex = F.Id("v");
        Formula row = Call("insert", vertex, Call("neighborFinset", g, vertex));
        return Disp(WithGraph(All("v", F.Id("V"), Equal(Call("closedRow", g, vertex), row))));
    }

    private static Formula ClosedRowsDefinition()
    {
        Formula g = F.Id("G"), s = F.Id("s");
        Formula union = QualifiedCall("Finset", "biUnion", s, Call("closedRow", g));
        return Disp(WithGraph(All("s", Call("Finset", F.Id("V")),
            Equal(Call("closedRows", g, s), union))));
    }

    private static Formula AdmissibleRowsDefinition()
    {
        Formula g = F.Id("G"), k = F.Id("k"), i = F.Id("I"), j = F.Id("J");
        Formula finset = Call("Finset", F.Id("V"));
        Formula subset = Seq(j, Sp, Subseteq, Sp, i);
        Formula required = new Formula.Binary(k, FormulaBinaryOperator.Add, Card(j));
        Formula surplus = AtMost(required, Card(Call("closedRows", g, j)));
        Formula body = All("J", finset,
            Implies(subset, Implies(QualifiedCall("Finset", "Nonempty", j), surplus)));
        return Disp(WithGraph(All("k", Naturals, All("I", finset,
            new Formula.Logic(Call("AdmissibleRows", g, k, i), FormulaLogicOperator.Iff,
                Parenthesized(body))))));
    }

    private static Formula BlockInequalitiesDefinition()
    {
        Formula g = F.Id("G"), k = F.Id("k"), blocks = F.Id("blocks"), b = F.Id("B");
        Formula finset = Call("Finset", F.Id("V"));
        Formula blocksAsSet = Parenthesized(Seq(blocks, Sp, Colon, Sp, Call("Set", finset)));
        Formula disjoint = QualifiedCall("Set", "PairwiseDisjoint", blocksAsSet, F.Id("id"));
        Formula member = Seq(b, Sp, InMacro, Sp, blocks);
        Formula nonempty = All("B", finset,
            Implies(member, QualifiedCall("Finset", "Nonempty", b)));
        Formula countMinusOne = new Formula.Binary(Card(blocks), FormulaBinaryOperator.Subtract, D(1));
        Formula required = new Formula.Binary(k, FormulaBinaryOperator.Multiply, countMinusOne);
        Formula boundary = new Formula.Binary(Card(Call("closedRows", g, b)),
            FormulaBinaryOperator.Subtract, Card(b));
        Formula sum = Seq(new Formula.Subscript(Sum, member), Sp, Parenthesized(boundary));
        Formula body = All("blocks", Call("Finset", finset),
            Implies(disjoint, Implies(Parenthesized(nonempty),
                Implies(AtMost(D(2), Card(blocks)), AtMost(required, sum)))));
        return Disp(WithGraph(All("k", Naturals,
            new Formula.Logic(Call("BlockInequalities", g, k), FormulaLogicOperator.Iff,
                Parenthesized(body)))));
    }

    private static Formula ClosedRowCard()
    {
        Formula g = F.Id("G"), vertex = F.Id("v");
        Formula size = new Formula.Binary(Call("degree", g, vertex), FormulaBinaryOperator.Add, D(1));
        return Disp(WithGraph(All("v", F.Id("V"), Equal(Card(Call("closedRow", g, vertex)), size))));
    }

    private static Formula RowCriterion()
    {
        Formula v = F.Id("V"), g = F.Id("G"), k = F.Id("k"), i = F.Id("I");
        Formula degreeBound = All("v", v,
            new Formula.Relation(k, FormulaRelationOperator.LessThanOrEqual, Call("degree", g, F.Id("v"))));
        Formula count = new Formula.Relation(QualifiedCall("Finset", "card", i),
            FormulaRelationOperator.Equal,
            new Formula.Binary(QualifiedCall("Fintype", "card", v), FormulaBinaryOperator.Subtract, k));
        Formula rows = Bind(Exists, "I", Call("Finset", v),
            new Formula.Logic(count, FormulaLogicOperator.And, Call("AdmissibleRows", g, k, i)));
        Formula criterion = new Formula.Logic(Call("BlockInequalities", g, k),
            FormulaLogicOperator.Iff, Parenthesized(rows));
        return Disp(WithGraph(All("k", Naturals,
            new Formula.Logic(Parenthesized(degreeBound), FormulaLogicOperator.Implies, criterion))));
    }

    private static DocumentBlock Definition(string id, string title, string declaration, Formula formula, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(title),
            StatementSource.FromAuthor(formula), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);
    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Card(Formula set) => QualifiedCall("Finset", "card", set);

    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);

    private static Formula AtMost(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);

    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);

    private static Formula QualifiedCall(string owner, string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(owner), Dot, F.Id(name))), [.. args]);

    private static Formula All(string name, Formula domain, Formula body) =>
        Bind(Forall, name, domain, body);

    private static Formula Bind(Formula quantifier, string name, Formula domain, Formula body) =>
        Seq(quantifier, Sp, Parenthesized(Seq(F.Id(name), Sp, Colon, Sp, domain)), Comma, Sp, body);

    private static Formula Parenthesized(Formula body) => Seq(Open, body, Close);

    private static Formula Instance(Formula type, Formula body) =>
        Seq(OpenBracket, type, CloseBracket, Comma, Sp, body);

    private static Formula WithGraph(Formula body)
    {
        Formula v = F.Id("V"), g = F.Id("G");
        return All("V", F.Id("Type"), Instance(Call("Fintype", v), Instance(Call("DecidableEq", v),
            All("G", Call("SimpleGraph", v), Instance(Call("DecidableRel", Seq(g, Dot, F.Id("Adj"))), body)))));
    }
}
