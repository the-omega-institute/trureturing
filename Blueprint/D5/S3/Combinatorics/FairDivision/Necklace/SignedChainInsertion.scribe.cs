using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FairDivision.Necklace;

internal sealed class SignedChainInsertionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Words/alonetal2026fairnecklaces");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The number of full north chains containing a missing-rank face is determined by the missing rank and the last coordinate.",
        H("One missing rank in a signed chain"),
        Blocks(
            Paragraph(Text("For a missing interior rank, the neighbouring words differ in exactly two signed positions, giving two insertions. For a missing top rank, the final partial word gives zero extensions if the last coordinate is negative, two if it is positive, and one if it is unassigned.")),
            Paragraph(Text("These counts supply the face multiplicities in the hemisphere incidence argument.")),
            Describe.Lean(
                DescribeId.Create("signed-chain-insertion-signed-word"),
                DeclarationHandle.Create(Module + ".SignedWord"),
                H("Signed word"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A finite set of pairs of a coordinate and a Boolean sign."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("signed-chain-insertion-support"),
                DeclarationHandle.Create(Module + ".support"),
                H("Support"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The set of first coordinates occurring in the signed set."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("signed-chain-insertion-consistent"),
                DeclarationHandle.Create(Module + ".Consistent"),
                H("Consistent"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At most one sign per coordinate."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("signed-chain-insertion-rank"),
                DeclarationHandle.Create(Module + ".rank"),
                H("Rank"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The cardinality of the assigned coordinate set."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("signed-chain-insertion-rank-eq-card"),
                DeclarationHandle.Create(Module + ".rank_eq_card"),
                H("Rank eq card"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For a consistent word, the rank equals the number of signed pairs."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("signed-chain-insertion-of-subset"),
                DeclarationHandle.Create(Module + ".of_subset"),
                H("Of subset"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every subset of a consistent word is consistent."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("signed-chain-insertion-gap-iff-exists-insert"),
                DeclarationHandle.Create(Module + ".gap_iff_exists_insert"),
                H("Gap iff exists insert"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Assume upper is consistent and lower is a subset of upper. Then lower is a subset of s, s is a subset of upper, and rank s equals rank lower plus one if and only if there exists a signed pair in upper outside lower whose insertion into lower gives s."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("signed-chain-insertion-partial-north-chain"),
                DeclarationHandle.Create(Module + ".PartialNorthChain"),
                H("Partial north chain"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Nested consistent words of the indicated ranks with one positive rank missing and a positive last coordinate at the top whenever the top is present."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("signed-chain-insertion-before"),
                DeclarationHandle.Create(Module + ".before"),
                H("Before"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The rank immediately before the missing rank, with zero allowed."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("signed-chain-insertion-after"),
                DeclarationHandle.Create(Module + ".after"),
                H("After"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The rank immediately after a missing rank below the top."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("signed-chain-insertion-permitted"),
                DeclarationHandle.Create(Module + ".Permitted"),
                H("Permitted"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A consistent word of the missing rank that nests with the given chain and satisfies the north condition when it fills the top."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("signed-chain-insertion-insertions"),
                DeclarationHandle.Create(Module + ".insertions"),
                H("Insertions"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The finite set of permitted words at the missing rank."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("signed-chain-insertion-mem-insertions"),
                DeclarationHandle.Create(Module + ".mem_insertions"),
                H("Mem insertions"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Membership in the insertion set is the permitted insertion condition."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("signed-chain-insertion-insertions-eq-image-gap"),
                DeclarationHandle.Create(Module + ".insertions_eq_image_gap"),
                H("Insertions eq image gap"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Below the top, the insertion set is the image of the difference of the neighbouring words under insertion into the lower word."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("signed-chain-insertion-card-insertions-of-lt"),
                DeclarationHandle.Create(Module + ".card_insertions_of_lt"),
                H("Card insertions of lt"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A missing rank strictly below the top has exactly two insertions."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("signed-chain-insertion-card-insertions-of-top"),
                DeclarationHandle.Create(Module + ".card_insertions_of_top"),
                H("Card insertions of top"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A missing top has zero, two or one insertions according as the last coordinate has negative sign, positive sign or is unassigned in the preceding word."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("signed-chain-insertion-rank-index"),
                DeclarationHandle.Create(Module + ".RankIndex"),
                H("Rank index"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The natural indices from zero through the given dimension."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("signed-chain-insertion-north-full-chain"),
                DeclarationHandle.Create(Module + ".NorthFullChain"),
                H("North full chain"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Nested consistent signed words at every rank, with the last coordinate positive in the top word."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("signed-chain-insertion-extends"),
                DeclarationHandle.Create(Module + ".Extends"),
                H("Extends"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A full north chain extends the partial chain if it agrees at each present rank."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("signed-chain-insertion-completion-equiv"),
                DeclarationHandle.Create(Module + ".completionEquiv"),
                H("Completion equiv"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Permitted insertions correspond bijectively to full north chains extending the given partial chain."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("signed-chain-insertion-card-completions"),
                DeclarationHandle.Create(Module + ".card_completions"),
                H("Card completions"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The cardinality of full north-chain extensions is two below the top, with the stated last-coordinate count at the top."))),
                DescribeRole.Theorem))));
}
