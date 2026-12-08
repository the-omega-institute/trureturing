using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Compositions;

internal sealed class BlecherIlluminationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Compositions/BlecherIllumination.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/blecher2025casting");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Corner and cell visibility, skew-height records, and marked objects for ordered positive compositions.",
        H("Northwest light on composition bargraphs"),
        Blocks(
            Describe.Lean(DescribeId.Create("height"),
                DeclarationHandle.Create(Owner + "height"),
                H("Column height"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The zero-based column height is the corresponding positive part, with value zero "
                        + "beyond the last part."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("skew-height"),
                DeclarationHandle.Create(Owner + "skewHeight"),
                H("Skew height"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Add the zero-based column index to its height, as in the skew model of §1."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("prefix-max"),
                DeclarationHandle.Create(Owner + "prefixMax"),
                H("Maximum of the earlier skew heights"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Take the maximum of the skew heights over the first k columns, using zero for the "
                        + "empty prefix."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("record-jump"),
                DeclarationHandle.Create(Owner + "recordJump"),
                H("Increase in the maximum"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Subtract the maximum over earlier columns from the current skew height, with "
                        + "natural-number subtraction."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("strict-record"),
                DeclarationHandle.Create(Owner + "StrictRecord"),
                H("Strict record"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The skew height at the indicated column raises the running maximum."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("large-jump"),
                DeclarationHandle.Create(Owner + "LargeJump"),
                H("Nonfirst jump of at least two"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The index is positive and the increase in the skew maximum is at least two."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("corner-lit"),
                DeclarationHandle.Create(Owner + "CornerLit"),
                H("Northwest visibility of a corner"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "For the corner at abscissa x and height y, each column i to its left must have "
                        + "height plus i + 1 at most x + y. Equality permits tangency. At x = 0 the test is "
                        + "vacuous."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cell-lit"),
                DeclarationHandle.Create(Owner + "CellLit"),
                H("Northwest visibility of a square"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "A square with bottom b is valid when b is below its column height. It is lit if "
                        + "its lower-left corner is visible, or if its upper-left corner is visible and the "
                        + "square is the top square."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("lit-node-heights"),
                DeclarationHandle.Create(Owner + "litNodeHeights"),
                H("Visible node heights"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The heights lie in the integer interval open at the earlier skew maximum minus "
                        + "the column index and closed at the part height."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("lit-cell-bottoms"),
                DeclarationHandle.Create(Owner + "litCellBottoms"),
                H("Bottom heights of lit squares"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Filter the bottom heights from zero up to the column height, exclusive, by the "
                        + "square visibility test."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("node-count"),
                DeclarationHandle.Create(Owner + "nodeCount"),
                H("Lit nodes in one composition"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Sum the number of visible node heights over the columns."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cell-count"),
                DeclarationHandle.Create(Owner + "cellCount"),
                H("Lit squares in one composition"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Sum the cardinalities of the sets of lit square bottoms over the columns."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("column-count"),
                DeclarationHandle.Create(Owner + "columnCount"),
                H("Lit columns in one composition"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Count the columns at which the skew height sets a strict record."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("large-jump-count"),
                DeclarationHandle.Create(Owner + "largeJumpCount"),
                H("Nonfirst large jumps in one composition"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Count the nonfirst columns at which the skew maximum increases by two or more."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("total-nodes"),
                DeclarationHandle.Create(Owner + "totalNodes"),
                H("Total lit nodes at a fixed weight"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Sum the lit-node count over all ordered positive compositions of n."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("total-cells"),
                DeclarationHandle.Create(Owner + "totalCells"),
                H("Total lit cells at a fixed weight"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Sum the lit-square count over all ordered positive compositions of n."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("total-columns"),
                DeclarationHandle.Create(Owner + "totalColumns"),
                H("Total lit columns at a fixed weight"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Sum the strict-record count over all ordered positive compositions of n."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("replace-part"),
                DeclarationHandle.Create(Owner + "replacePart"),
                H("Replacing a part"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Replace the specified valid part by a positive height. The balance equation fixes "
                        + "the new weight."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("marked-record"),
                DeclarationHandle.Create(Owner + "MarkedRecord"),
                H("One marked strict record"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "A composition together with a valid column index at a strict record, including "
                        + "the first column."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("marked-nonfirst-record"),
                DeclarationHandle.Create(Owner + "MarkedNonfirstRecord"),
                H("One marked nonfirst strict record"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "A composition with a strict-record column of positive index."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("marked-large-jump"),
                DeclarationHandle.Create(Owner + "MarkedLargeJump"),
                H("One marked nonfirst large jump"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "A composition with a nonfirst column where the skew maximum increases by at least "
                        + "two."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("marked-node"),
                DeclarationHandle.Create(Owner + "MarkedNode"),
                H("One marked lit node"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "A composition with a valid column index and a height in that column's "
                        + "visible-node interval."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("nonfirst-jump-equiv"),
                DeclarationHandle.Create(Owner + "nonfirstJumpEquiv"),
                H("Bijection for marked nonfirst jumps"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Decrease the marked part by one to send a nonfirst large jump at weight n + 1 to "
                        + "a nonfirst strict record at weight n. Increasing the same part is the inverse."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("height-eq-get-elem"),
                DeclarationHandle.Create(Owner + "height_eq_getElem"),
                H("Height at a valid position"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "At a valid index the height is the corresponding entry of the list of parts."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("height-pos"),
                DeclarationHandle.Create(Owner + "height_pos"),
                H("Positivity of a part"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Each valid column has positive height."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("height-le"),
                DeclarationHandle.Create(Owner + "height_le"),
                H("Part bounded by the weight"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The height of each valid column is at most the total weight."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("strict-record-iff"),
                DeclarationHandle.Create(Owner + "strictRecord_iff"),
                H("Test for a strict record"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "A strict record occurs exactly when the current skew height exceeds the maximum "
                        + "over earlier columns."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("record-jump-zero"),
                DeclarationHandle.Create(Owner + "recordJump_zero"),
                H("Jump in the first column"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The empty prefix has maximum zero, so the first jump is the first part height."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mem-lit-node-heights"),
                DeclarationHandle.Create(Owner + "mem_litNodeHeights"),
                H("Membership in the visible-node interval"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For j at most the composition length, membership says the height h is positive "
                        + "and at most the current height, and h + j exceeds the earlier skew maximum."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cell-lit-iff-two-corners"),
                DeclarationHandle.Create(Owner + "cellLit_iff_two_corners"),
                H("The two-corner visibility test"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For a valid square, the visibility test is equivalent to at least two of the four "
                        + "corners being lit. A lower-right corner cannot be lit on a valid square. An "
                        + "upper-right corner can be lit only on a top square. The first column is fully lit "
                        + "because its left edge has no preceding blocker."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mem-lit-cell-bottoms"),
                DeclarationHandle.Create(Owner + "mem_litCellBottoms"),
                H("Membership detects lit squares"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "A bottom height belongs to the filtered set exactly when its square satisfies the "
                        + "visibility test."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("node-count-eq-prefix-max"),
                DeclarationHandle.Create(Owner + "nodeCount_eq_prefixMax"),
                H("The total node count telescopes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The total number of lit nodes in a composition is its maximum skew height. Each "
                        + "column contributes the increase in the running maximum."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("length-le-node-count"),
                DeclarationHandle.Create(Owner + "length_le_nodeCount"),
                H("Length bound for lit nodes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The number of parts is at most the node count. For a nonempty composition the "
                        + "last skew height is at least the length."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cell-count-add-large-jump-count"),
                DeclarationHandle.Create(Owner + "cellCount_add_largeJumpCount"),
                H("Correction from nodes to cells"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "In each composition the lit-square count plus the count of nonfirst jumps of size "
                        + "at least two equals the lit-node count. A first column contributes all its "
                        + "squares. In each later column a large jump leaves the lowest corresponding square "
                        + "with only one lit corner."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("replace-part-length"),
                DeclarationHandle.Create(Owner + "replacePart_length"),
                H("Length after replacing a part"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Changing a valid part leaves the number of columns unchanged."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("height-replace-part-self"),
                DeclarationHandle.Create(Owner + "height_replacePart_self"),
                H("Height at the replaced position"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The height at the changed index equals the replacement height."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("prefix-max-replace-part"),
                DeclarationHandle.Create(Owner + "prefixMax_replacePart"),
                H("Earlier maxima after replacing a part"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Replacing the part at index j preserves the skew maximum over the first k columns "
                        + "whenever k is at most j."))),
                DescribeRole.Theorem))));
}
