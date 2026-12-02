using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class HiddenGapExposuresDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "What distribution does an observer see after discarding independently drawn integer waiting times between exposures?",
        H("Finite exposure windows after independent random gaps"),
        Blocks(
            Paragraph(Text("Let E be normalized expectation on a commutative real algebra of observables. On one clock boundary the installation stays with probability ρ and is redrawn with probability 1−ρ. The associated operator is Pᵤf=uf+(1−u)(Ef)1 at retention u. The gaps are independent draws from one clock and independent of the raw installation process. Their weights wₙ≥0 on the nonnegative integers sum to one. Set r=∑ₙwₙρⁿ. For probability laws on actual installations, take the observable algebra to be bounded measurable real functions, use integration for E and use indicator functions to read finite event probabilities. The algebraic statement only calls on linearity and E1=1.")),
            Describe.Lean(DescribeId.Create("hidden-gap-exposures"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/HiddenGapExposures.hidden_gap_exposures"),
                H("One effective retention for every finite observation window"),
                StatementSource.FromAuthor(Disp(Seq(Begin,Grp(F.Id("aligned")),
                    Amp,D(0),Le,Rho,Le,D(1),Sp,Rightarrow,Sp,Open,F.Id("L"),Open,F.Id("z"),Close,Sp,Leftrightarrow,Sp,F.Id("z"),Eq,F.Id("r"),Close,Comma,RowBreak,
                    Amp,F.Id("P"),Underscore,Rho,Caret,F.Id("n"),Eq,F.Id("P"),Underscore,Grp(Rho,Caret,F.Id("n")),Comma,RowBreak,
                    Amp,F.Id("H"),Open,F.Id("F"),Comma,F.Id("a"),Close,Eq,F.Id("E"),Open,F.Id("a"),F.Id("U"),Underscore,F.Id("r"),Open,F.Id("F"),Close,Close,Comma,RowBreak,
                    Amp,F.Id("M"),Underscore,D(2),Eq,F.Id("u"),F.Id("E"),Open,F.Id("f"),F.Id("g"),Close,Comma,Quad,Sp,F.Id("M"),Underscore,D(3),Eq,F.Id("u"),F.Id("v"),F.Id("E"),Open,F.Id("f"),F.Id("g"),F.Id("h"),Close,
                    End,Grp(F.Id("aligned"))))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Here L(z) means that the exposure law holds with candidate coefficient z. Under 0≤ρ≤1, L(z) holds exactly when z=r. On the balanced two-point space take the centered contrast (1,−1). Its square has expectation one. The hidden one-gap covariance of this contrast equals z under L(z), and the forward identity evaluates the same covariance to r. This identifies the coefficient for the whole class of observable algebras. Outside the admissible range the implications in L carry no constraint on z. The superscript n on P denotes n-fold composition, including n=0. For a finite list F of later observations and an initial weight a, H sums a fresh independent gap at each list entry, propagating the current weight by P with its tagged retention before multiplying by the next observation. With no observation left it returns the expectation of the current weight. The fixed-retention backward recursion is Uᵣ([])=1 and Uᵣ(f::F)=Pᵣ(f Uᵣ(F)). The displayed identity gives the hidden-gap reading for every initial weight and finite list, and hence the exposed joint event probabilities at stationarity.")),
                    Paragraph(Text("For two tagged steps the displayed second and third readings are E[f Pᵤg] and E[f Pᵤ(g Pᵥh)]. They require Ef=Eh=0; the middle observable g may have any mean. For hidden gaps the corresponding factors are r and r². Products of distinct observables allow, for example, different centered readouts at the three successive visits.")),
                    Paragraph(Text("Composition multiplies the two retentions because the reset preserves constants and E1=1. For arbitrary weights a and b, E[(Pᵤa)b] and E[a(Pᵤb)] both equal uE[ab]+(1−u)(Ea)(Eb). In the induction on the word, the remaining likelihood is fixed after the first observation. The first gap then occurs only in this affine pairing, and its countable sum replaces ρⁿ by r. Absolute convergence follows from 0≤ρⁿ≤1. In the third reading, the reset branch at the first gap is killed by Ef=0 and at the second gap by Eh=0.")),
                    Paragraph(Text("For the prime-power exposure clock, use wₙ proportional to Λ(n)n⁻ˢ for s>1 and give n=0 zero weight. The book compares the one-turn and two-turn orthogonal waist paths of equal duration at their second-order crossing. The installation is retained or refreshed from Haar measure, the heights refresh independently, and both routes use the same centered readout. The selected path laws have different installation third moments. A nonzero exposure difference therefore requires a common r>0. When they have the same effective retention r, the signed difference of their third centered exposure readings is r² times the difference of the installation third moments. When the rates differ, the difference is r₂²m₂−r₁²m₁ for installation third moments m₁,m₂. For this positive-gap clock, ρ=0 gives r=0 and the third exposure readings coincide. The book gives the defining path laws and their third moments, followed by the prime-power normalization and near-permanent-retention asymptotics. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7338553370 and https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7338637871"))),
                DescribeRole.Theorem))));
}
