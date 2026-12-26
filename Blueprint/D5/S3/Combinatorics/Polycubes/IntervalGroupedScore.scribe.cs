using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class IntervalGroupedScoreDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "IntervalGroupedScore";
    private static readonly LibraryNoteRef Schrijver =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/schrijver2017coursecombinatorialoptimization");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two interval linear programs recover the grouped integer score on a two-change row path.",
        H("Global Grouped Scores from Interval Linear Programs"),
        Blocks(
            Describe.Lean(DescribeId.Create("opposed-col"),
                DeclarationHandle.Create(Module + ".opposedCol"),
                H("Disagreement with the first row"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a nonempty finite row order and arbitrary column type with Boolean membership, the matrix entry is one where the row disagrees with the first row and zero otherwise."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("opposed-col-interval"),
                DeclarationHandle.Create(Module + ".opposedCol_interval"),
                H("The ones form one interval of rows"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Under at most two adjacent changes in each Boolean membership column, the disagreement column is one at every row lying between any two of its one entries."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reflect"),
                DeclarationHandle.Create(Module + ".reflect"),
                H("Root-dependent coordinate reflection"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With subtraction available, keep a coordinate when the root row contains its column. Otherwise subtract the coordinate from its capacity."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("reflect-involutive"),
                DeclarationHandle.Create(Module + ".reflect_involutive"),
                H("Reflection applied twice"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For coordinates in an additive commutative group, reflecting twice using the same membership and capacities gives the original function."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reflect-bounds"),
                DeclarationHandle.Create(Module + ".reflect_bounds"),
                H("Coordinate reflection preserves the box"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In a linearly ordered additive commutative group with order-compatible addition, if every coordinate is between zero and its capacity, every reflected coordinate is in the same interval."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("coeff"),
                DeclarationHandle.Create(Module + ".coeff"),
                H("Coefficient of a Boolean membership bit"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A true membership bit has integer coefficient one. A false bit has coefficient negative one."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("original-rows"),
                DeclarationHandle.Create(Module + ".originalRows"),
                H("The original score at a listed row"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For finitely many columns and coordinates in a commutative ring, add the cast integer offset to twice the sum of the signed coordinates in a row of a nonempty finite order."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("oriented-offset"),
                DeclarationHandle.Create(Module + ".orientedOffset"),
                H("Offset after reflection"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For finitely many columns with integer capacities, add twice the sum of the signed capacities of the columns absent from the first row to the original row's integer offset."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("oriented-row"),
                DeclarationHandle.Create(Module + ".orientedRow"),
                H("The score in oriented coordinates"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For finitely many columns and coordinates in a commutative ring, take the cast oriented offset plus twice the sum of all coordinates, then subtract four times the sum of the coordinates where the row disagrees with the root."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("orient-exact"),
                DeclarationHandle.Create(Module + ".orient_exact"),
                H("The same score in both orientations"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For finitely many columns and coordinates in a commutative ring, the original score of the reflected coordinates equals the oriented score of the unreflected coordinates at each listed row."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("offsets-same-parity"),
                DeclarationHandle.Create(Module + ".offsets_same_parity"),
                H("Offsets share the first row's parity"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any nonempty finite listing of rows in a finite direction cover and any natural radius, the integer offsets at every listed row and the root agree modulo two."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("all-interval-columns-totally-unimodular"),
                DeclarationHandle.Create(Module + ".all_interval_cols_tu"),
                H("Binary interval columns imply total unimodularity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Schrijver),
                Blocks(Paragraph(Text(
                    "In each column the entries are zero or one and the ones are consecutive " +
                    "in the finite row order. Every square minor then has determinant zero, " +
                    "one or minus one. This is the interval-matrix argument of Corollary 8.4c " +
                    "with the interval convention transposed."))),
                DescribeRole.Theorem),
            Describe.Lean(
            DescribeId.Create("grouped-best-eq-residue-max"),
            DeclarationHandle.Create(Module + ".grouped_best_eq_residue_max"),
            H("Two height residues recover the exact grouped maximin score"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Schrijver),
            Blocks(
                Paragraph(Text(
                    "List all rows of a nonempty cover in an order where each occupied membership " +
                    "pattern changes at most twice. Repeated rows are allowed. Reflect the count in " +
                    "its capacity when the pattern is absent from the root row, and absorb the " +
                    "translation into each row offset. Let B mark where membership differs from " +
                    "the root. Each column of B is an interval. With reflected counts y, the row " +
                    "score is its translated offset plus twice the sum of y minus four times its " +
                    "row of B applied to y.")),
                Paragraph(Text(
                    "Subtract the common offset parity p and divide each translated offset by two " +
                    "to obtain a_i. For e equal to zero or one, maximize four times the height t " +
                    "plus twice the sum of y plus 2e+p. Each group has capacity equal to its " +
                    "number of axes times the integer part of half the radius. The other " +
                    "constraints bound t+(By)_i by the integer floor of (a_i-e)/2. The larger of the " +
                    "two real program optima equals the original grouped integer score. Each " +
                    "program has integral maximizing coordinates.")),
                Paragraph(Text(
                    "For fixed integer counts, put q equal to the minimum of a_i minus 2(By)_i. " +
                    "The remainder of q on division by two selects the residue that recovers the " +
                    "score exactly. To pass from real program optima " +
                    "to integer coordinates, add the all-ones height column and identity slack " +
                    "columns. Sorting minor rows and taking first differences reduces interval " +
                    "columns to directed incidence, as in Schrijver's Corollary 8.4c with the " +
                    "interval convention transposed. The least rounded right-hand side minus " +
                    "the sum of capacities is feasible at any allowed counts. Raising a lower " +
                    "height to this bound improves the objective. Translate the bound to zero " +
                    "to bound the height and slacks above by the shifted right-hand sides. " +
                    "The resulting integer box fiber supplies an " +
                    "integral maximizer, using the same tight-constraint principle as Theorem 8.1.")),
                Paragraph(Text(
                    "When the original offsets agree modulo four, the translated offsets still " +
                    "agree modulo four. The parity of a at the root selects the winning residue. " +
                    "Its optimum exceeds the other by two and equals the maximum score on the " +
                    "original real count box. The proof assumes the supplied row order and makes " +
                    "no claim about an order search or solver running time."))),
            DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalRowFiber")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "GroupedFillTick")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Fourier/CharacterSelection/SignedIncidenceTotalUnimodularity"))
        ]));
}
