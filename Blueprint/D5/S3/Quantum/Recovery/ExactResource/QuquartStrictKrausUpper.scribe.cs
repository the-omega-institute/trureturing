using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ExactResource;
internal sealed class QuquartStrictKrausUpperDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "QuquartStrictKrausUpper", H("Universal ququart strictly incoherent Kraus upper bound"), Blocks(
            Paragraph(Text("The four-dimensional strictly incoherent case of Streltsov et al.'s general upper-bound tightness question is treated using actual PSD support-block rank reduction. Any finite strictly incoherent Kraus representation has an equivalent representation with at most forty-eight factors and identical Choi matrix. The matching exact lower witness is a separate source-level result; this module states the universal upper direction natively.")),
            Describe.Lean(DescribeId.Create("range-zero-pair"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausUpper.range_zero_pair"),
                H("Rank-three range contains a nonzero vector vanishing on two coordinates"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual complex matrix range has rank at least three; projecting onto two prescribed coordinates leaves a nonzero kernel by rank-nullity."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psd-rank-three-pair-transfer"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausUpper.psd_rank_three_pair_transfer"),
                H("Actual PSD rank-three block admits supported rank-one removal"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Spectral Gram factorization and a normalized preimage yield a nonzero removable outer product vanishing at the two prescribed inputs."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("feasible-compact"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausUpper.feasible_compact"),
                H("Compactness of feasible PSD support-block allocations"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual feasible block set is the continuous Gram image of a compact factor fiber with bounded coordinates."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exists-minimizer"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausUpper.exists_minimizer"),
                H("An actual minimum of local diagonal cost exists"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The finite family of PSD blocks with fixed Choi sum admits a global minimizer for every diagonal cost."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("price-drop"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausUpper.price_dropN"),
                H("Literal permutation cycle prices decrease on every shared coordinate"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The twenty-four reflected-insertion permutations and literal integer prices are checked on every cyclic edge and shared coordinate."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("sio-low-rank-blocks"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausUpper.sio_low_rank_blocks"),
                H("Every feasible ququart SIO block family admits rank-two blocks"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If a minimum block has rank at least three, the removable outer product on shared coordinates transfers to its successor and strictly decreases cost, a contradiction."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("bounded-support-repack"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausUpper.bounded_support_repack"),
                H("Spectral repacking counts exactly the nonzero eigenvalue factors"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The finite dependent family of nonzero eigenvalues has cardinal equal to the summed block ranks and gives exactly the same embedded Choi sum."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("sio-universal-upper"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausUpper.sio_universal_upper"),
                H("Universal ququart SIO Kraus bound forty-eight"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Any arbitrary finite family of actual strictly incoherent factors can be replaced by at most forty-eight strictly incoherent factors with identical Choi matrix."))), DescribeRole.Theorem)
        )));
}
