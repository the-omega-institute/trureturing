using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.Projection;

internal sealed class BranchingTwirlSharpCounterexampleDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact native scalar certificates for an S3-to-C2 branching counterexample. The written quantum assembly and the reduction of arbitrary quantum decoders to these scalar inequalities remain separate; this module does not assert a full matrix/channel minimax theorem.",
        H("Exact branching scalar minimax certificate"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("err-root"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.err_root"),
                H("Exact algebraic error"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The proposed error (1+sqrt(7))/6 is a root of 6e squared minus 2e minus 1."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("err-interval"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.err_interval"),
                H("Exact error interval"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The error is strictly between 3/5 and 61/100; no floating approximations enter the proof."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("pivot-expr"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.pivot_expr"),
                H("Two exact pivot formulas"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Under the quadratic root condition the affine pivot (10+12e)/29 equals 4e squared divided by 1+4e squared."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("pivot-interval"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.pivot_interval"),
                H("Pivot in the probability interval"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Under the stated error interval the pivot belongs to the closed unit interval."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("decoder-columns"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.decoder_columns"),
                H("Nonnegative normalized decoder columns"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The columns (e,0,1-e) and (d,1-d,0), where d=(e+2)/9, are nonnegative and each sums to one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("upper-factor"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.upper_factor"),
                H("Exact upper PSD residual factor"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two-denominator residual in p equals its positive-coefficient squared distance to the pivot, under the exact algebraic root condition."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("coeff-pos"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.coeff_pos"),
                H("Positive upper residual coefficient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The coefficient of the squared pivot residual is positive throughout the stated error interval."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("scalar-upper"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.scalar_upper"),
                H("Uniform scalar decoder upper"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The sum of the two fractions with denominators first(e,p)+e and second(e,p)+e is at most one on the closed probability interval."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("scalar-upper-attained"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.scalar_upper_attained"),
                H("Upper equality at the pivot"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At the pivot the scalar upper sum is exactly one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("lower-factor"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.lower_factor"),
                H("Exact lower residual factor"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The squared lower-ratio residual equals ((e-1) squared+4) times the squared pivot deviation."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("lower-ratio-le"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.lowerRatio_le"),
                H("Universal scalar ratio maximum"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The ratio (p+2sqrt(p(1-p)))/(p+2) is at most e on the closed probability interval."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("lower-ratio-attained"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.lowerRatio_attained"),
                H("Exact lower ratio witness"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The lower ratio attains e at the pivot."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("scalar-lower-optimal"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.scalar_lower_optimal"),
                H("Exact optimal scalar threshold"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A real constant bounds the lower ratio on the entire closed probability interval exactly when it is at least the proposed algebraic error."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("canonical-gap"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.canonical_gap"),
                H("Strict canonical comparison"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The sharp scalar error is strictly less than (sqrt(5)-1)/2."))),
                DescribeRole.Theorem))));
}
