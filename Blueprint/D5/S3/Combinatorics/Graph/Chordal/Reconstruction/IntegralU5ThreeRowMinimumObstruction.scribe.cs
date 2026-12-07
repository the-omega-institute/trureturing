using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chordal.Reconstruction;

internal sealed class IntegralU5ThreeRowMinimumObstructionDocument : IScribeDocumentDefinition
{
    private const string Root = "D5/S3/Combinatorics/Graph/Chordal/Reconstruction/";
    private const string Main = "IntegralU5ThreeRowMinimumObstruction";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three is the minimum size of a pairwise distance-six family in integral U₅ with no common length-three right fit.",
        H("The minimum three-row obstruction in integral U₅"),
        Blocks(
            Paragraph(Text("Integral U₅ is the group of upper triangular integer matrices with diagonal entries one. "
                + "A letter is a conjugate of a signed elementary transvection at a first-superdiagonal entry. "
                + "Word distance at most k means that XY⁻¹ is a product of at most k letters.")),
            Result("rank-one-letters", "IntegralU5/GroupAndMetric", "isConjElem_iff_rankOneLetter",
                "The normalized rank-one rectangles are exactly the letters",
                "A conjugate has a signed rank-one increment supported on the rectangle across its axis. "
                + "Its normalized column and row have pivot entries one. Conversely the conjugating column "
                + "and inverse row can be set independently in disjoint triangular blocks."),
            Result("horizontal-length-bound", Main, "horiz_l1_le_wordLen",
                "Horizontal norm is bounded by word length",
                "The first superdiagonal adds under multiplication. Each letter contributes one signed unit, "
                + "so summing absolute values bounds the horizontal norm by the number of factors."),
            Result("two-row-fit", Main, "two_rows_admit_length_three_fit",
                "Two rows admit a common length-three right fit",
                "Split a word of length at most six for XY⁻¹ into UV with both lengths at most three. "
                + "Right multiplication by Y⁻¹V⁻¹ sends X and Y to U and V⁻¹."),
            Result("three-row-distances", Main, "three_row_witness_pairwise_dist_le_six",
                "The three explicit rows have pairwise distance at most six",
                "The rows A, B and C have columnwise strict-upper coordinates (0,1,−1,0,1,0,1,1,0,2), "
                + "(0,1,1,0,2,0,−1,4,−1,−2) and (0,0,0,1,1,3,0,0,0,0). "
                + "Each of AB⁻¹, AC⁻¹ and BC⁻¹ is checked by multiplying an explicit ordered list of six letters."),
            Result("three-row-obstruction", Main, "three_row_witness_no_length_three_fit",
                "The three rows have no common length-three right fit",
                "The horizontal length bound forces the translating multiplier to have zero first superdiagonal. "
                + "The exact signed multiplicities then follow by applying a linear functional that attains three on each translated row "
                + "and is bounded by one on every letter.",
                "Write u, v and s for multiplier entries 13, 14 and 24 modulo two. A single axis-two letter "
                + "and two axis-four letters require entry 14 to be the product of entries 13 and 24 modulo two. "
                + "For A and B this gives v = (1 + u)(1 + s) and v = (1 + u)s. All three letters for C lie on axis three, "
                + "which forces u = 0. The two equations for v then differ by one."),
            Result("minimum-three", Main, "integral_u5_min_obstruction_size_three",
                "The exact minimum obstruction size is three",
                "The empty family fits with the identity and a singleton fits with its inverse. The two-row factor split "
                + "gives the remaining smaller case, and the three displayed rows give the obstruction."))));

    private static DocumentBlock.Describe Result(string id, string module, string declaration, string heading,
        params string[] paragraphs) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Root + module + "." + declaration),
            H(heading), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(paragraphs.Select(text => Paragraph(Text(text))).ToArray()), DescribeRole.Theorem);
}
