using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.TensorNetworks.BridgeGraph;

internal sealed class SquareBlockSmallPartitionsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/TensorNetworks/BridgeGraph/SquareBlockSmallPartitions";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Classify square Cartesian partitions through five nonempty blocks.",
        H("Small square Cartesian partitions"),
        Blocks(
            Paragraph(Text(
                "For finite row and column sets X and Y, a partition consists of a finite label set T " +
                "and subsets I(t) of X and J(t) of Y of equal cardinality for each t. Each pair (x,y) " +
                "belongs to exactly one I(t) × J(t). HasPartition(X,Y,k) asserts the existence of such " +
                "a partition with at most k labels having J(t) nonempty. A label with J(t) empty also " +
                "has I(t) empty, so both kinds of incidence ignore empty blocks.")),
            Describe.Lean(
                DescribeId.Create("small-budget-iff"),
                DeclarationHandle.Create(Owner + ".small_budget_iff"),
                H("Classification through four blocks"),
                StatementSource.FromAuthor(SmallBudgetFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Suppose X and Y are nonempty and 1 ≤ k ≤ 4. Put a = min(|X|,|Y|) and " +
                        "b = max(|X|,|Y|). BudgetFits(k,a,b) holds when (a,b) is a positive integer " +
                        "multiple of one of these pairs and k is at least its displayed count. " +
                        "Count 1 gives (1,1). Count 2 gives (1,2). Count 3 gives (1,3) and (2,3). " +
                        "Count 4 gives (1,4), (2,5), (3,4) and (3,5). The equivalence gives a " +
                        "partition for every admitted pair, with either order of the carriers.")),
                    Paragraph(Text(
                        "For a < b, take the shorter side as the rows. If no block spans those rows, " +
                        "every column is incident with at least two blocks. Equal block side sizes " +
                        "give equal total row and column incidences. The common total is at least " +
                        "2b > 2a, so some row meets at least three blocks. Each column meets exactly " +
                        "one of those blocks and at least one other block. At most one label is " +
                        "available outside the chosen row's blocks, forcing a block with all b " +
                        "columns and therefore b rows. This contradicts a < b.")),
                    Paragraph(Text(
                        "A block spanning all rows has a columns, disjoint from every other " +
                        "nonempty block's columns. Deleting it gives dimensions a and b − a at " +
                        "one less budget. Conversely choose any a columns as the strip, partition " +
                        "the complement, and restore the strip. A square uses a single block. " +
                        "The ordered pairs in the table are obtained by iterating this recurrence. " +
                        "The proof uses finite enumeration to relabel nonempty blocks, with empty " +
                        "labels available for padding."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("minimum-five"),
                DeclarationHandle.Create(Owner + ".minimum_five"),
                H("The five-by-six minimum"),
                StatementSource.FromAuthor(MinimumFiveFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For arbitrary finite X and Y of cardinalities five and six respectively, " +
                        "a partition exists with budget five and every admissible budget is at least five.")),
                    Paragraph(Text(
                        "The first three rows meet the column triples {0,1,2} and {3,4,5}. " +
                        "The last two rows meet the column pairs {0,1}, {2,3} and {4,5}. " +
                        "These are the five blocks of Quantum Geometry §19.4.1. Transport the " +
                        "partition along bijections for arbitrary carriers of sizes five and six. " +
                        "The pair (5,6) is absent from the four-block table."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("budget-five-iff"),
                DeclarationHandle.Create(Owner + ".budget_five_iff"),
                H("Classification at budget five"),
                StatementSource.FromAuthor(FiveBlockFormula(least: false)),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take nonempty finite carriers and let a ≤ b be their sorted cardinalities. " +
                        "If a = b, a single square suffices. If a < b and a block spans the shorter " +
                        "side, removing that block leaves the two dimensions a and b − a with at " +
                        "most four nonempty blocks. Conversely, a partition of those dimensions " +
                        "extends by restoring a square on a columns.")),
                    Paragraph(Text(
                        "If no block spans the shorter side, FiveSquareNonspanning.nonspanning_iff " +
                        "applies with five available labels and the actual number of nonempty " +
                        "blocks. It gives exactly five nonempty blocks and the two scaled " +
                        "dimension pairs (5d,6d) and (6d,7d) for d > 0. Its converse constructs " +
                        "a partition for each such pair."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("least-five-iff"),
                DeclarationHandle.Create(Owner + ".least_five_iff"),
                H("Dimension pairs with least budget five"),
                StatementSource.FromAuthor(FiveBlockFormula(least: true)),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A partition with at most five blocks and none with at most four has " +
                        "minimum five, since any partition with fewer blocks also satisfies " +
                        "the four-block budget. The four-block classification excludes its " +
                        "eight earlier families. For a residual pair (p d,q d), strip restoration " +
                        "gives (p d,(p+q)d) or (q d,(p+q)d). The four families that first occur " +
                        "at budget four give eight new pairs, and the nonspanning case gives two. " +
                        "Together the classifications determine every minimum through five " +
                        "in Quantum Geometry §19.4.1, in either order and at every positive " +
                        "integer scale."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "For this routing family, equal side cardinalities supply the block bijections " +
                "in RectangularBlockPartition.unitary_exact_width. That theorem gives exact product " +
                "rank equal to the number of nonempty blocks on the original local spaces. " +
                "The minimum here is over the square-block routing family.")),
            Paragraph(Text(
                "Otsuki §1 defines balanced biclique edge partitions of " +
                "general graphs. See Library/QuantumRouting/otsuki2013balancedbicliques.md. " +
                "Kenyon Theorem 1 bounds the number of geometric square tiles needed for rectangles " +
                "with coprime sides. See Library/QuantumRouting/kenyon1996fewestsquares.md. " +
                "Brooks, Smith, Stone and Tutte §1 associate a polar net to each oriented geometric " +
                "squared rectangle. See Library/QuantumRouting/brooks1940squaredrectangles.md.")))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula SmallBudgetFormula()
    {
        var x = F.Id("X");
        var y = F.Id("Y");
        var k = F.Id("k");
        var a = F.Id("a");
        var b = F.Id("b");
        var sorted = And(
            new Formula.Relation(a, FormulaRelationOperator.Equal,
                new Formula.Apply(Min, [Card(x), Card(y)])),
            new Formula.Relation(b, FormulaRelationOperator.Equal,
                new Formula.Apply(Max, [Card(x), Card(y)])));
        var budget = new Formula.RelationChain(FormulaRelationOperator.LessThanOrEqual,
            [F.D(1), k, F.D(4)]);
        var assumptions = And(And(Call("Finite", x), Call("Finite", y)),
            And(And(Call("Nonempty", x), Call("Nonempty", y)),
                And(budget, sorted)));
        var conclusion = new Formula.Logic(
            Call("HasPartition", x, y, k), FormulaLogicOperator.Iff,
            Call("BudgetFits", k, a, b));
        var claim = new Formula.Logic(assumptions, FormulaLogicOperator.Implies, conclusion);
        return Disp(All("X", F.Id("Type"), All("Y", F.Id("Type"),
            All("k", F.Id("Nat"), All("a", F.Id("Nat"), All("b", F.Id("Nat"), claim))))));
    }

    private static Formula MinimumFiveFormula()
    {
        var x = F.Id("X");
        var y = F.Id("Y");
        var k = F.Id("k");
        var assumptions = And(And(Call("Finite", x), Call("Finite", y)),
            And(Equal(Card(x), F.D(5)), Equal(Card(y), F.D(6))));
        var lowerBound = All("k", F.Id("Nat"), new Formula.Logic(
            Call("HasPartition", x, y, k), FormulaLogicOperator.Implies,
            new Formula.Relation(F.D(5), FormulaRelationOperator.LessThanOrEqual, k)));
        var conclusion = And(Call("HasPartition", x, y, F.D(5)), lowerBound);
        return Disp(All("X", F.Id("Type"), All("Y", F.Id("Type"),
            new Formula.Logic(assumptions, FormulaLogicOperator.Implies, conclusion))));
    }

    private static Formula FiveBlockFormula(bool least)
    {
        var x = F.Id("X");
        var y = F.Id("Y");
        var a = F.Id("a");
        var b = F.Id("b");
        var d = F.Id("d");
        var assumptions = And(And(Call("Finite", x), Call("Finite", y)),
            And(And(Call("Nonempty", x), Call("Nonempty", y)),
                And(Equal(a, new Formula.Apply(Min, [Card(x), Card(y)])),
                    Equal(b, new Formula.Apply(Max, [Card(x), Card(y)])))));
        Formula ScaledPair(byte p, byte q) => And(Equal(a, Scale(p, d)), Equal(b, Scale(q, d)));
        Formula PositiveScale(Formula pairs) =>
            new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("d"), F.Id("Nat"),
                And(Lt(F.D(0), d), pairs));
        Formula partition = Call("HasPartition", x, y, F.D(5));
        Formula criterion;
        if (least)
        {
            partition = And(partition, new Formula.Not(Call("HasPartition", x, y, F.D(4))));
            criterion = PositiveScale(new[]
            {
                ScaledPair(1, 5), ScaledPair(2, 7), ScaledPair(3, 7), ScaledPair(3, 8),
                ScaledPair(4, 5), ScaledPair(4, 7), ScaledPair(5, 6), ScaledPair(5, 7),
                ScaledPair(5, 8), ScaledPair(6, 7)
            }.Aggregate(Or));
        }
        else
        {
            var residual = new Formula.Binary(b, FormulaBinaryOperator.Subtract, a);
            var fits = Call("BudgetFits", F.D(4),
                new Formula.Apply(Min, [a, residual]), new Formula.Apply(Max, [a, residual]));
            criterion = Or(Equal(a, b),
                Or(And(Lt(a, b), fits), PositiveScale(Or(ScaledPair(5, 6), ScaledPair(6, 7)))));
        }
        var conclusion = new Formula.Logic(partition, FormulaLogicOperator.Iff, criterion);
        return Disp(All("X", F.Id("Type"), All("Y", F.Id("Type"),
            All("a", F.Id("Nat"), All("b", F.Id("Nat"),
                new Formula.Logic(assumptions, FormulaLogicOperator.Implies, conclusion))))));
    }

    private static Formula Scale(byte factor, Formula d) =>
        factor == 1 ? d : new Formula.Binary(F.D(factor), FormulaBinaryOperator.Multiply, d);

    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);

    private static Formula Or(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Or, right);

    private static Formula Card(Formula carrier) => Seq(Lvert, Sp, carrier, Rvert);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
}
