using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.TensorNetworks.BridgeGraph;

internal sealed class SquareBlockSmallPartitionsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/TensorNetworks/BridgeGraph/SquareBlockSmallPartitions";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Classify square Cartesian partitions through four nonempty blocks and determine the minimum at dimensions five by six.",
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
                StatementSource.FromAuthor(Disp(new Formula.Logic(
                    Call("HasPartition", F.Id("X"), F.Id("Y"), F.Id("k")),
                    FormulaLogicOperator.Iff, Call("BudgetFits", F.Id("k"), F.Id("a"), F.Id("b"))))),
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
                StatementSource.FromAuthor(Disp(new Formula.Logic(
                    Call("HasPartition", F.Id("X"), F.Id("Y"), F.D(5)),
                    FormulaLogicOperator.And,
                    new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("k"), F.Id("Nat"),
                        new Formula.Logic(Call("HasPartition", F.Id("X"), F.Id("Y"), F.Id("k")),
                            FormulaLogicOperator.Implies,
                            new Formula.Relation(F.D(5), FormulaRelationOperator.LessThanOrEqual,
                                F.Id("k"))))))),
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
            Paragraph(Text(
                "For this routing family, equal side cardinalities supply the block bijections " +
                "in RectangularBlockPartition.unitary_exact_width. That theorem gives exact product " +
                "rank equal to the number of nonempty blocks on the original local spaces. " +
                "The minimum here is over the square-block routing family.")),
            Paragraph(Text(
                "The table and the incidence proof are derived in research issue #42159 for " +
                "Quantum Geometry §19.4.1. Otsuki §1 defines balanced biclique edge partitions of " +
                "general graphs. See Library/QuantumRouting/otsuki2013balancedbicliques.md. " +
                "Kenyon Theorem 1 bounds the number of geometric square tiles needed for rectangles " +
                "with coprime sides. See Library/QuantumRouting/kenyon1996fewestsquares.md. " +
                "Brooks, Smith, Stone and Tutte §1 associate a polar net to each oriented geometric " +
                "squared rectangle. See Library/QuantumRouting/brooks1940squaredrectangles.md.")))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
}
