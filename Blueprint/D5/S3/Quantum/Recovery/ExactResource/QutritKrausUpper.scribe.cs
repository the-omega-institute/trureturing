using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ExactResource;
internal sealed class QutritKrausUpperDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "QutritKrausUpper", H("Universal sharp qutrit incoherent Kraus upper bounds"), Blocks(
            Paragraph(Text("The remaining upper-bound part of Qiao et al.'s 2020 qutrit question is proved here natively. Every finite arbitrary-width incoherent Kraus representation admits another of at most twenty-seven factors, and every strictly incoherent representation admits another of at most twelve factors, with exactly the same actual Choi matrix. The matching physical lower witnesses are proved in the companion modules. The proof does not assume a minimum with any rank property: actual feasibility and compactness supply the minimum, and the PSD overlap-transfer theorem forces block ranks.")),
            Describe.Lean(DescribeId.Create("feasible-of-kraus"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.feasible_of_kraus"),
                H("Actual Kraus representations give feasible support-block families"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The original arbitrary finite factor family is grouped into actual support Gram blocks with PSD entries and exactly the original Choi matrix."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("factor-fiber-compact"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.factorFiber_compact"),
                H("Actual factor fiber is compact"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each Gram factor coordinate has squared norm bounded by a fixed diagonal Choi entry, and the Choi condition is continuous and closed, yielding compactness inside a product of closed balls."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("feasible-compact"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.feasible_compact"),
                H("Positive-semidefinite support-block allocations are compact"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The entire feasible block set is the continuous Gram image of the actual compact factor fiber by spectral factorization."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exists-minimizer"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.exists_minimizer"),
                H("An actual global diagonal-cost minimizer exists"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Continuous diagonal cost attains a global minimum on every nonempty feasible compact block family."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("minimizer-forbids-transfer"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.minimizer_forbids_transfer"),
                H("A true PSD overlap transfer cannot decrease the minimum"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A shared supported outer product can be subtracted and added to the neighboring actual PSD blocks without changing their Choi sum; strict diagonal price drop makes the objective smaller and yields a contradiction."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("io-low-rank-blocks"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.io_low_rank_blocks"),
                H("Every feasible IO support family admits rank-one blocks"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual twenty-seven Hamming-neighbor supports and literal strictly decreasing overlap prices force every block of the minimum to have rank at most one."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("sio-low-rank-blocks"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.sio_low_rank_blocks"),
                H("Every feasible SIO permutation family admits rank-two blocks"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The six literal permutation supports and selected distinct incoming/outgoing costs force all blocks of the strict minimum to have rank at most two."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("bounded-support-repack"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.bounded_support_repack"),
                H("Exact spectral repacking preserves the Choi matrix and counts nonzero ranks"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The nonzero-eigenvalue factors of the actual PSD blocks form a dependent finite set whose cardinal is the sum of block ranks and whose Gram sum is exactly unchanged."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("io-universal-upper"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.io_universal_upper"),
                H("Universal qutrit IO Kraus upper bound twenty-seven"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An arbitrary finite family of actual incoherent factors can be replaced by a finite family of at most twenty-seven actual incoherent factors with identical Choi matrix."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("sio-universal-upper"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QutritKrausUpper.sio_universal_upper"),
                H("Universal qutrit SIO Kraus upper bound twelve"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An arbitrary finite family of actual strictly incoherent factors can be replaced by at most twelve actual strictly incoherent factors with identical Choi matrix."))), DescribeRole.Theorem)
        )));
}
