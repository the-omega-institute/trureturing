using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZeroData.CenteredLi;

internal sealed class CoreDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Weil/ZeroData/CenteredLi/Core.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite ordinate packets, harmonic drift and discrete mean-square norms.",
        H("Finite zero packets and discrete square mean"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("a"),
                DeclarationHandle.Create(Prefix + "a"),
                H("The Cayley amplitude"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every real height t, a(t) is the reciprocal of one half plus i times t."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("q"),
                DeclarationHandle.Create(Prefix + "q"),
                H("The Cayley frequency"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every real height t, q(t)=1-a(t)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("kernel"),
                DeclarationHandle.Create(Prefix + "kernel"),
                H("The conjugate-paired kernel"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every natural n and real t, K(n,t)=2 Re(a(t) q(t)^n)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("packet"),
                DeclarationHandle.Create(Prefix + "packet"),
                H("Inclusive finite packets"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a positive-ordinate spectrum S, real T and natural n, p(S,T,n) is the finite sum of m(j) K(n,gamma(j)) over all ordinates gamma(j)<=T."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mainterm"),
                DeclarationHandle.Create(Prefix + "mainTerm"),
                H("The smooth zero-count main term"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For real t, M(t)=t/(2 pi) times (log(t/(2 pi))-1)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("maindensity"),
                DeclarationHandle.Create(Prefix + "mainDensity"),
                H("The derivative of the smooth count"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For real t, Mprime(t)=log(t/(2 pi))/(2 pi). This equals the derivative of M at every positive height."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("error"),
                DeclarationHandle.Create(Prefix + "error"),
                H("The inclusive counting discrepancy"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every positive-ordinate spectrum S and real t, E(S,t)=N(S,t)-M(t). The count includes the upper endpoint."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("remainder"),
                DeclarationHandle.Create(Prefix + "remainder"),
                H("The strict-tail discrepancy remainder"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a spectrum S, real U and natural n, R(S,U,n)=-E(S,U) K(n,U)-integral_(U,infinity) E(S,t) dK(n,t)/dt dt. The integration domain excludes U."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("smoothhead"),
                DeclarationHandle.Create(Prefix + "smoothHead"),
                H("The finite smooth head"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For real U and natural n, J(U,n) is the oriented integral from zero to U of K(n,t) Mprime(t)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("drift"),
                DeclarationHandle.Create(Prefix + "drift"),
                H("The harmonic centering discrepancy"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For natural n, r(n)=(H(n)-H(floor(n/2))-log 2)/2."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("meansquare"),
                DeclarationHandle.Create(Prefix + "meanSquare"),
                H("The discrete square mean"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a real sequence f and natural N, Q(f,N)=sum_(0<=n<N) f(n)^2/N. For N=0 the sum is empty and Q(f,0)=0."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("sample"),
                DeclarationHandle.Create(Prefix + "sample"),
                H("The finite sample vector"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a real sequence f and natural N, the sample vector in Euclidean N-space has coordinate f(n) at every n<N."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("meannorm"),
                DeclarationHandle.Create(Prefix + "meanNorm"),
                H("The root mean square"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a real sequence f and natural N, the root mean square is the Euclidean sample norm divided by sqrt(N). Its value at N=0 is zero."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("meannorm-nonneg"),
                DeclarationHandle.Create(Prefix + "meanNorm_nonneg"),
                H("Nonnegativity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The root mean square is nonnegative for every real sequence and every natural sample size."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("meannorm-sq"),
                DeclarationHandle.Create(Prefix + "meanNorm_sq"),
                H("The root mean square squares to the square mean"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every real sequence f and natural N, the square of its root mean square equals Q(f,N), including N=0."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sample-add"),
                DeclarationHandle.Create(Prefix + "sample_add"),
                H("Addition of sample vectors"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For real sequences f and g and every natural N, sampling f+g gives the sum of their sample vectors."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sample-sub"),
                DeclarationHandle.Create(Prefix + "sample_sub"),
                H("Subtraction of sample vectors"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For real sequences f and g and every natural N, sampling f-g gives the difference of their sample vectors."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("meannorm-add-le"),
                DeclarationHandle.Create(Prefix + "meanNorm_add_le"),
                H("The finite mean-square triangle inequality"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For all real sequences f and g and natural N, the root mean square of f+g is at most the sum of the two root mean squares."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("meannorm-reverse-triangle"),
                DeclarationHandle.Create(Prefix + "meanNorm_reverse_triangle"),
                H("The reverse triangle inequality"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For all real sequences f and g and natural N, the absolute difference of their root mean squares is at most the root mean square of f-g."))),
                DescribeRole.Theorem))));
}
