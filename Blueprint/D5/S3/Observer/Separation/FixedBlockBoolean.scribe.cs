using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Separation;

internal sealed class FixedBlockBooleanDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Observer/Separation/FixedBlockBoolean.";
    private static LibraryNoteRef Source =>
        LibraryNoteRef.Create("D5/L/Observer/finkhannam2022booleancomposition");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Recover the intrinsic Boolean splits of a fixed-block composition and count its distinct realized functions.",
        H("Fixed-Block Boolean Compositions"),
        Blocks(
            Paragraph(Text("The index type I labels the fixed input blocks X i. Inputs range over the entire Cartesian product. Each first-layer table returns a bit from its own block. An outer table takes all of these bits and returns a value in Y.")),
            Paragraph(Text("For finite types the raw assignment count is |Y| to the power 2^|I| times the product of 2^|X i| over the blocks. This counts every assignment to the inner and outer tables. The realized function count identifies assignments that give the same output at every input.")),
            Entry("fixed-block-eval", "evaluate", "Evaluation on the full product",
                "Evaluate each block table on its own input and give the resulting vector of bits to the outer table."),
            Entry("fixed-block-realized", "Realized", "Realized functions",
                "A full-product function is realized if it has some fixed-block Boolean composition. Each function occurs once in this subtype."),
            Theorem("fixed-block-active-partition", "active_partition_iff", "The intrinsic split of an active block",
                "Suppose that changing only block i can change an evaluated function. Two values of that block give equal outputs in every setting of the other blocks if and only if the inner bit table gives them equal bits.",
                "Equal bits give equal outer inputs. If the two bits differ, they exhaust the possible bits. Equality for these two block values in every context would then give the same output after any change of block i, contradicting sensitivity."),
            Entry("fixed-block-split", "Split", "Oriented two-class splits",
                "A split is a surjective map from one block to Bool that takes its chosen reference input to false."),
            Entry("fixed-block-essential", "Essential", "Outer tables sensitive at every coordinate",
                "An outer table is essential when changing only any given bit can change its output in some context."),
            Entry("fixed-block-data", "Data", "Reduced parameters",
                "A finite set of active blocks, one oriented split per active block, and an essential outer table on those blocks."),
            Entry("fixed-block-decoding", "decode", "Evaluation of reduced parameters",
                "Evaluate the oriented splits on their input coordinates and pass those bits to the essential outer table."),
            Theorem("fixed-block-support", "eval_sensitive_iff", "The recorded support is the true support",
                "With surjective splits and an essential outer table, a block is sensitive for the evaluation if and only if it belongs to the given set.",
                "Outside the set the block is ignored. Inside the set an outer sensitivity witness can be lifted to input assignments differing only at that block, since every retained split is surjective."),
            Describe.Lean(DescribeId.Create("fixed-block-data-equivalence"),
                DeclarationHandle.Create(Owner + "dataEquiv"), H("Unique reduced parameters"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For finite I and a chosen reference input in each X i, evaluation gives an equivalence from reduced parameters to realized functions. The block and output types can be infinite. Singleton blocks contribute no active split. The empty index yields one function per output value. An empty output type yields no function, since the reference inputs give a point in the full product.")),
                    Paragraph(Text(
                        "A realized function can have infinitely many sensitive blocks if I is infinite, as the identity Boolean-vector function shows. On a promised subset, distinct blocks can be constrained to agree, so changing one block independently may be impossible.")),
                    Paragraph(Text(
                        "Recover the active blocks from sensitivity of the function. The contextual equivalence of block values recovers each split kernel, and the reference input fixes which class receives false. Thus an unoriented active split is determined up to complementation. Surjectivity onto the whole retained Boolean cube determines the reduced outer table.")),
                    Paragraph(Text(
                        "Conversely, normalize every active bit of an arbitrary representation and restrict the output to those bits. Equality of the selected bits lets one replace their block inputs while preserving the original bit vector. Then replace all remaining coordinates using the least sensitive support theorem. This proves factorization through the selected bits, with every retained coordinate sensitive."))),
                DescribeRole.Definition),
            Entry("fixed-block-essential-count-def", "essentialCount", "Signed count of essential tables",
                "For n inputs and m output values, sum over j from zero through n the product of (-1)^(n-j), the binomial coefficient choose(n,j), and m^(2^j)."),
            Theorem("fixed-block-essential-count", "card_essential", "Exact count of essential outer tables",
                "For finite I and finite Y, the cardinality of the essential tables is the signed count evaluated at |I| and |Y|.",
                "The intersection of omissions in a set of bits consists of arbitrary tables on the complementary bits. Apply inclusion-exclusion to the omitted coordinates, then group terms by the number of remaining bits."),
            Theorem("fixed-block-distinct-count", "card_realized", "Exact count of distinct compositions",
                "Let the block index, all input blocks and the output type be finite, and choose a reference input in each block. Sum over active sets S the essential outer count at |S| and |Y| times the product over i in S of 2^(|X i|-1)-1. The empty active set counts constant functions.",
                "Take the cardinality of the reduced parameter equivalence. An oriented split has one fixed entry and at least one true entry, which gives the product factors. The scalar Boolean-output case was counted by Fink and Hannam."))));

    private static DocumentBlock Entry(string id, string name, string title, string statement) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string title, string statement, string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(statement)), Paragraph(Text(proof))), DescribeRole.Theorem);
}
