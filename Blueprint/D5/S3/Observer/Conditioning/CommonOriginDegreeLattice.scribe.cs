using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class CommonOriginDegreeLatticeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which integer prime exponents can independent channels reveal after the common installation origin is removed?",
        H("The degree lattice of common-origin channel monomials"),
        Blocks(
            Paragraph(Text("Use one native channel for each prime coordinate. Each extra channel has a nonnegative integer factor vector Aᵢ on the same coordinates, is independently read, and contains one copy of the same unknown installation phase. Assign integer powers bⱼ to the native channels and wᵢ to the extras. Cancelling that origin requires Σⱼbⱼ+Σᵢwᵢ=0, while the target is vⱼ=bⱼ+ΣᵢwᵢAᵢⱼ. Write T(v) for attainability under those two requirements. Put D(v)=Σⱼvⱼ and let g be the gcd of the integer degree defects ΣⱼAᵢⱼ−1, taking g=0 for no extra channels.")),
            Describe.Lean(DescribeId.Create("common-origin-degree-lattice"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/CommonOriginDegreeLattice.attainable_iff_degree"),
                H("Total degree divisibility characterizes the entire exponent lattice"),
                StatementSource.FromAuthor(Disp(Seq(
                    F.Id("T"), Open, F.Id("v"), Close, Sp, Leftrightarrow, Sp,
                    F.Id("divides"), Open, F.Id("g"), Comma, F.Id("D"), Open, F.Id("v"), Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Summing the target equations over the primes and cancelling Σb against Σw gives D(v)=Σᵢwᵢ(ΣⱼAᵢⱼ−1). Each summand is divisible by g. Conversely, finite integer Bézout supplies coefficients giving a combination of the defects equal to g. If D(v)=gq, multiply each of these coefficients by q to obtain w. Set bⱼ=vⱼ−ΣᵢwᵢAᵢⱼ. The target equations then hold componentwise. Summing these newly defined native powers and using the Bézout combination verifies cancellation of the common origin.")),
                    Paragraph(Text("With only native primes the calculated modulus is zero, so attainable vectors have total degree zero. Adding a single semiprime port gives defect one and permits every integer exponent vector. With one extra degree-three port, all and only the even total degrees occur. Extra ports need independent observations with the shared origin: multiplying two existing readings also doubles their common installation phase. In the doubled-direction clock installation, the independent port at address n observes exp(2iτ+4iγ log n), with one free common angle τ and one shared ordinate γ. Cancelling the common angle leaves exp(4iγ log x), where x is the product of the primes raised to the components of v. The attainable v therefore select the frequencies 4 log x. The frozen riemannHypothesis in D5.S3.Zeros.GRH supplies Re(s)=1/2 at a nontrivial zero s. The separate Landau estimate averages the selected character over zero heights, using x⁴ when x>1 and conjugation when x<1. The integer channel equations already give the exponent classification. See Appendix C.1 of the unification book. https://github.com/the-omega-institute/trureturing-books/blob/1df52eb7626b8fca1e178bc6c72bf870a8f02670/books/omega-unification/en/appendix-c.md#the-landau-sum-with-a-sharp-height-cutoff https://github.com/the-omega-institute/trureturing-books/issues/6171#issuecomment-7358310053"))),
                DescribeRole.Theorem))));
}
