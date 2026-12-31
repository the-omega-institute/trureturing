using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ExactResource;
internal sealed class QutritStrictKrausLowerDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "QutritStrictKrausLower", H("Exact qutrit strictly incoherent Kraus witness"), Blocks(
            Paragraph(Text("The strictly incoherent branch of Qiao et al.'s qutrit upper-bound question is answered by twelve in the accompanying written proof. This module proves an explicit physical Choi matrix has strictly incoherent Kraus rank exactly twelve, including both the actual arbitrary-width lower bound and a literal twelve-factor representation. The universal upper rank reduction for every strictly incoherent channel remains in the written proof.")),
            Describe.Lean(DescribeId.Create("private-entry"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.private_entry"),
                H("Actual permutation-private Choi entries"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each off-diagonal on a permutation support is carried by only that one embedded three-coordinate block."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("group-private"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.group_private"),
                H("Strictly incoherent nonsingleton factor groups are disjoint"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two supported positions determine the full permutation, and every factor obeying the actual strict row and column condition belongs to at most one such permutation group."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("group-at-least-two"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.group_at_least_two"),
                H("Nonreal triple product forces two factors per block"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The three private block entries have a nonzero imaginary triple product, whereas any one-factor triple product is real. Each group of factors of the actual Choi matrix therefore contains at least two elements."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-strict-lower"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.actualStrict_lower"),
                H("Every strictly incoherent factorization needs twelve factors"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The six disjoint permutation-factor groups force the lower bound twelve for any finite factor index type of a strict Kraus representation of the literal Choi matrix."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("local-factorization"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.local_factorization"),
                H("Exact two-vector positive block factorization"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two exact real diagonal masses involving square root thirteen and the explicit complex vectors give the shifted block entrywise as a Gram sum of two vectors."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("altered-sum"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.altered_sum"),
                H("All diagonal transfers preserve the actual Choi matrix"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal six shifted blocks have exactly the same embedded Choi sum as the initial blocks."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("strict-trace"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.strict_trace"),
                H("Exact output partial trace is identity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The Choi witness satisfies the trace-preserving marginal exactly, not merely numerically."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-strict-exists"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.actualStrict_exists"),
                H("Twelve literal strictly incoherent factors attain the lower bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two concrete factors on each of the six permutation supports produce the actual trace-preserving Choi matrix and obey every strict row and column support condition."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("strict-psd"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.strict_psd"),
                H("Strict witness is positive semidefinite"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual concrete factors give positive semidefiniteness of the actual complex matrix by the matrix Gram theorem."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("io-psd"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower.io_psd"),
                H("The prior normalized IO witness is positive semidefinite"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The normalized twenty-seven-factor IO witness from the supplier is likewise positive semidefinite by its literal finite Gram representation."))), DescribeRole.Theorem)
        )));
}
