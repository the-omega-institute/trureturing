using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class RetentionRiskCrossingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which probabilities of retaining a hidden height reverse the ranking of two preparations in a finite pulse experiment?",
        H("A finite retain-or-refresh crossing from block moments"),
        Blocks(
            Paragraph(Text("Consider n+1 pulses, with mutually independent Bernoulli retention decisions. The entire family of retention decisions is independent of the initial height and every prospective refresh height. Those heights are independent draws from the same preparation. Conditional on the height path and the retention decisions, each pulse address is drawn independently from the law at its current height. A boundary retains the current height with probability r. Given a height, the address is ambiguous with probability a. Each preparation supplies moments m(j) or v(j) of a. In a block of j pulses sharing one hidden height, the all-ambiguous probability is the expectation of the jth power of its conditional ambiguity. The formal statement permits arbitrary real moment profiles. The probability interpretation uses moments of actual preparations.")),
            Paragraph(Text("A retention pattern determines a composition c of n+1, an ordered list of positive block lengths. Let b be the number of blocks, k=n+1−b the number of retained boundaries, and w(c) the product of m over the blocks minus the product of v. Write g(r) for the sum of w(c) times rᵏ(1−r)ⁿ⁻ᵏ over all compositions. The odds polynomial P(z) sums w(c)zᵏ over the same patterns, combining equal powers. Its sign variations count the changes between successive nonzero coefficients.")),
            Describe.Lean(DescribeId.Create("retention-crossing"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/RetentionRiskCrossing.retention_crossing"),
                H("Odds factorization and the unique bracketed reversal"),
                StatementSource.FromAuthor(Disp(Seq(
                    Begin, Grp(F.Id("aligned")),
                    Amp, F.Id("r"), Neq, D(1), Rightarrow, Sp,
                    F.Id("g"), Open, F.Id("r"), Close, Eq, Open, D(1), Minus, F.Id("r"), Close, Caret, Grp(F.Id("n")),
                    F.Id("P"), Open, Frac, Grp(F.Id("r")), Grp(D(1),Minus,F.Id("r")), Close, RowBreak,
                    Amp, D(0), Leq, Sp, F.Id("l"), Lt, F.Id("h"), Leq, D(1), Comma, Quad, Operatorname,
                    Grp(F.Id("var")), Open, F.Id("P"), Close, Leq, D(1), Comma, Quad, Sp,
                    F.Id("g"), Open, F.Id("l"), Close, Gt, D(0), Gt, F.Id("g"), Open, F.Id("h"), Close, RowBreak,
                    Amp, Rightarrow, Sp, Exists, Sp, F.Id("t"), InMacro, Sp, Open, F.Id("l"), Comma, F.Id("h"), Close,
                    Quad, Sp, F.Id("g"), Open, F.Id("t"), Close, Eq, D(0), Comma, RowBreak,
                    Amp, Forall, Sp, F.Id("u"), InMacro, Sp, Open, D(0), Comma, D(1), Close, Quad, Sp,
                    Open, F.Id("g"), Open, F.Id("u"), Close, Eq, D(0), Leftrightarrow, Sp, F.Id("u"), Eq, F.Id("t"), Close,
                    Comma, RowBreak,
                    Amp, D(0), Lt, F.Id("u"), Lt, F.Id("t"), Rightarrow, Sp, F.Id("g"), Open, F.Id("u"), Close, Gt, D(0),
                    Comma, Quad, Sp, F.Id("t"), Lt, F.Id("u"), Lt, D(1), Rightarrow, Sp,
                    F.Id("g"), Open, F.Id("u"), Close, Lt, D(0), End, Grp(F.Id("aligned"))))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("For every real r other than 1, factor (1−r)ⁿ from the composition sum. Retention probabilities themselves lie in [0,1]. The remaining monomials are evaluated at the odds r/(1−r). Descartes' rule bounds the number of positive polynomial roots, counted with multiplicity, by the coefficient variation. The physical bracket may use l=0 or h=1. Opposite strict signs at its ends force a zero strictly between them. Those strict signs also exclude either bracket endpoint when propagating the risk ordering through the open physical interval. The odds increase strictly on the physical interval, giving uniqueness. Continuity also places the entire left interval on the positive side and the right interval on the negative side.")),
                    Paragraph(Text("For three pulses take one preparation with ambiguity 1/6 or 5/6 with equal probability. The other has ambiguity 1/4 with probability 5/8 and 11/12 with probability 3/8. Both means are 1/2. The second-moment difference is 1/144 and the third-moment difference is −1/144. The resulting gap is r(1−2r)/144. Independent rational calculation gives the crossing at 1/2. A closed-endpoint example takes two pulses, a first preparation constant at 1/2, and a second preparation equal to 1 with probability 1/3 and to 0 otherwise. Its gap is (5−8r)/36, with g(0)>0, g(1)<0 and its unique physical zero at 5/8.")),
                    Paragraph(Text("The waist-route erasure model assigns the same likelihood under the two routes to every all-ambiguous report. All other reports identify the route. A fair randomized guess on a common report makes both conditional route risks equal to half its total mass. Averaging the two risks with equal priors gives the matching lower bound, hence the minimax value. Let the reported gap be the five-node preparation’s minimax risk minus the continuous uniform preparation’s minimax risk on [992,1008]. The five nodes are the zeros with indices 644,649,651,652,653 and their specified positive weights. For both preparations the experimental program fixes the same positive scale s=a(γ₆₅₂), the probability of the ambiguous aperture at the 652nd zero. Its tabulated jth values are normalized moments of a/s. They can exceed one. To recover actual block probabilities multiply the jth tabulated value in each preparation by sʲ. Each composition of N pulses has total length N, so its product picks up the same factor sᴺ. The physical minimax-risk difference is the tabulated gap multiplied by sᴺ/2. This positive factor preserves the signs and root. The algebraic odds theorem uses real polynomial identities and Descartes’ rule. The bracket experiment uses finite certified zeta-zero heights and positive weights. For the interpretation of all nontrivial zero modes, the frozen declaration riemannHypothesis : RiemannHypothesis in D5.S3.Zeros.GRH gives Re(ρ)=1/2. Consequently x^(ρ−1/2)=exp(i Im(ρ) log x) for x>0. The independent draws, conditional emissions and positive preparation weights are assumptions of the instrument. https://github.com/the-omega-institute/trureturing/blob/2bd0d2a85e453f27db89937c70b09a463ae79580/D5/S3/Zeros/GRH.lean#L18 The ten-pulse normalized gap is positive at 0.922934 and negative at 0.922935. For seventeen pulses the same endpoint signs hold at 0.603389 and 0.603390. At each pulse length, on the physical interval 0<r<1 the continuous preparation has lower minimax risk below its crossing. The five-node preparation has lower risk above it. Their risks coincide at the crossing. The underlying zero-window, quadrature and coefficient estimates are supplied by the experimental source. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7335593272"))),
                DescribeRole.Theorem))));
}
