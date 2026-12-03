using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.TotalVariation;

internal sealed class HeterogeneousCountIdentifiabilityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/TotalVariation/HeterogeneousCountIdentifiability.";
    private static Formula V(string name) => F.Id(name);
    private static Formula Parity() => Seq(Call("G",Seq(Minus,D(1))), Sp, Eq, Sp,
        Call("w",V("I")), Sp, Prod, Underscore, Grp(V("i")), Open, Minus, D(2), Call("d",V("i")), Close);
    private static Formula Classification() => Seq(Call("Ident",V("f")), Sp, Iff, Sp, Call("R",V("d"),V("f")));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which statistics of the hidden reuse count are determined when only the number of reported agreements survives?",
        H("Three regimes for heterogeneous reporting without coordinate labels"),
        Blocks(
            Paragraph(Text("Fix a finite set I of n gates and a hidden reused subset M. Given M, the reports are independent. A gate outside M reports agreement with probability 1/2 and gate i inside M with probability 1/2+d(i), where d(i)=(1−2ηᵢ)/4 for the independent reporting flip rate ηᵢ. Arbitrary dependence among the hidden reuse bits is allowed. The detector observes only K, the number of agreements. Its probability-generating polynomial conditional on M is F_M(z)=∏ᵢ[(1+z)/2+1_{i∈M}d(i)(z−1)]. For a mixture w the observed polynomial is G(z)=∑_M w(M)F_M(z). The coefficients are the histogram of K. Equality at every real z determines equality of these finite polynomials. The formal algebra allows every real d and uses nonnegative unit-mass w for the identifiability criterion. The physical reporting rates range from zero to one. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7315911855")),
            Describe.Lean(
                DescribeId.Create("parity"), DeclarationHandle.Create(Prefix+"observed_parity"),
                H("The alternating histogram sum isolates the all-reuse mask"),
                StatementSource.FromAuthor(Disp(Parity())), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At z=−1, every refreshed gate contributes zero, and a reused gate i contributes −2d(i). Only M=I survives. The identity holds even for signed weights and the empty gate set. Dividing by the product recovers the all-reuse probability whenever every shift is nonzero."))),
                DescribeRole.Theorem),
            Paragraph(Text("Write Ident(f) when every pair of mask probability laws with the same observed count histogram gives the same expectation of f(|M|). The predicate R(d,f) has three cases. If any d(i)=0 it requires f(k)=f(0) for all 0≤k≤n. If all d(i) are equal and nonzero, R is true for every f. If all d(i) are nonzero and two differ, it requires f(k)=f(0) for 0≤k<n, leaving f(n) free. Values above n are unused.")),
            Describe.Lean(
                DescribeId.Create("three-regimes"), DeclarationHandle.Create(Prefix+"count_identifiability"),
                H("Zero, common nonzero and unequal nonzero shifts classify identifiability"),
                StatementSource.FromAuthor(Disp(Classification())), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A zero-shift gate can be inserted into any mask missing it with no change to the observation. This forces equality of f at successive counts all the way to n. For distinct shifts d(i),d(j), take any mask R missing both gates. The three conditional polynomials obey d(j)F_{R∪{i}}−d(i)F_{R∪{j}}+(d(i)−d(j))F_R=0. Their signed coefficients sum to zero. Splitting the coefficients into positive and negative parts and normalizing yields two genuine probability laws. Identifiability forces f(|R|+1)=f(|R|), so all values below n coincide. Conversely, the parity identity determines the remaining contribution f(n)w(I).")),
                    Paragraph(Text("At a common nonzero shift d let H(y)=∑_M w(M)y^|M|. The observed polynomial equals [(1+z)/2]^n H(y) with y=1+2d(z−1)/(1+z). Solving for z yields every real y except 1+2d. Equality of two observed polynomials therefore forces equality of their hidden count polynomials on an infinite set, and hence equality of every coefficient. This covers negative shifts, one gate, and the empty experiment.")),
                    Paragraph(Text("For two rates 0 and 1/10, the deterministic mask {2} and the mixture with probability 4/5 on {1} and 1/5 on the empty mask both give histogram (3/20,1/2,7/20). Their probabilities of exactly one reused gate are 1 and 4/5. Their full-mask probabilities coincide at zero, as predicted."))),
                DescribeRole.Theorem))));
}
