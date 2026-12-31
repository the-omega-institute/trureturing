using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ExactResource;
internal sealed class QuquartProtectedStrictKrausDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "QuquartProtectedStrictKraus", H("Protected MatrixMap ququart SIO optimum forty-eight"), Blocks(
            Paragraph(Text("The universal upper direction and matching lower witness are attached to the actual protected finite MatrixMap channel interface. The Choi convention is exact, and the named witness satisfies identity partial trace and positive semidefinite Choi.")),
            Describe.Lean(DescribeId.Create("protected-choi-eq"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QuquartProtectedStrictKraus.protected_choi_eq"),
                H("Exact protected Choi convention"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual protected Kraus map has exactly the same unnormalized Choi matrix as the support-level construction."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("protected-eq-iff-choi"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QuquartProtectedStrictKraus.protected_eq_iff_choi"),
                H("Protected channel equality is exactly Choi equality"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Protected Choi injectivity transfers every exact factor replacement to equality of actual linear matrix maps."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("protected-sio-upper"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QuquartProtectedStrictKraus.protected_sio_upper"),
                H("Universal actual protected strict Kraus bound forty-eight"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every finite strictly incoherent protected Kraus map admits at most forty-eight strict Kraus factors with exactly the same map."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("sio-channel-tp"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QuquartProtectedStrictKraus.sioChannel_tp"),
                H("The actual sharp channel is trace preserving"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Its exact normalized Choi has identity output trace and the protected Kraus trace-preservation theorem applies."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("sio-channel-lower"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QuquartProtectedStrictKraus.sioChannel_lower"),
                H("The actual protected channel requires at least forty-eight strict factors"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Any actual finite strictly incoherent Kraus representation of the named protected channel has at least forty-eight factors."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("sio-channel-choi-psd"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QuquartProtectedStrictKraus.sioChannel_choi_psd"),
                H("The actual protected sharp channel has positive semidefinite Choi"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Its Choi equals the actual normalized exact Gram matrix."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("sio-channel-has48"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QuquartProtectedStrictKraus.sioChannel_has48"),
                H("The actual protected sharp channel has a forty-eight-factor strict representation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The explicit family of twenty-four permutation supports with two factors each gives the matching finite representation."))), DescribeRole.Theorem)
        )));
}
