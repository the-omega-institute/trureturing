using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class LaggedRetentionInverseDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which adjacent and second-lag covariances arise from two independent memory rates, and which higher moments do they predict?",
        H("Recovering installation and clock memory from two lagged covariances"),
        Blocks(
            Paragraph(Text("Fix a route and a preparation with positive coefficients a and b. The instrument retains its installation with probability 0<ρ≤1 and its height with probability 0≤η≤1. With independent stationary redraws, its lag-k covariance is Cₖ=ρᵏ(a+bηᵏ). Here a is the mean square of the height-averaged centered click function on installations, and a+b is its full mean square. The two-channel covariance law is an input to the inverse below. For three consecutive clicks, write H(u,v)=h₀u²+2h₁uv+h₂v². The modeled third central moment is T=ρ²H(1−η,η). The four retention patterns for the two intervening clock gaps supply its three coefficients.")),
            Paragraph(Text("Write X=C₁, Y=C₂ and m=a+b. For arbitrary proposed readings set D=√((mY−X²)/(ab)). The feasibility test Φ(X,Y) is the conjunction X>0, X²≤mY, aD≤X and X+bD≤m. Define U=(X+bD)/m and V=(X−aD)/m. On the feasible region U is positive. The fitted rates are F(X,Y)=(U,V/U). Define z=D/X, r=(1+bz)/m and s=(1−az)/m there. The three displayed normalized readings Y/X², T/X² and C₃/X³ are asserted for every pair satisfying Φ(X,Y). In the display P(X,Y) denotes the set of physical rate pairs with first lag X and second lag Y.")),
            Describe.Lean(DescribeId.Create("lagged-inverse"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/LaggedRetentionInverse.lagged_inverse"),
                H("Physical image, unique rate pair and normalized higher readings"),
                StatementSource.FromAuthor(Disp(Seq(Begin, Grp(F.Id("aligned")),
                    Amp, Operatorname, Grp(F.Id("nonempty")), Open,F.Id("P"),Close, Leftrightarrow, Sp, Phi,Open,F.Id("X"),Comma,F.Id("Y"),Close,RowBreak,
                    Amp, F.Id("p"), InMacro, Sp, F.Id("P"), Rightarrow, Sp, F.Id("p"), Eq, F.Id("F"), Open,F.Id("X"),Comma,F.Id("Y"),Close,RowBreak,
                    Amp, Phi, Sp, Rightarrow, Sp, F.Id("F"),InMacro, Sp,F.Id("P"),Comma, Quad, Sp, F.Id("F"),Eq,Open,F.Id("X"),F.Id("r"),Comma,Frac,Grp(F.Id("s")),Grp(F.Id("r")),Close,RowBreak,
                    Amp, Phi, Sp, Rightarrow, Sp, Frac,Grp(F.Id("Y")),Grp(F.Id("X"),Caret,D(2)),Eq,Frac,Grp(D(1)),Grp(F.Id("m")),Plus,
                    Frac,Grp(F.Id("a"),F.Id("b")),Grp(F.Id("m")),F.Id("z"),Caret,D(2),RowBreak,
                    Amp, Phi, Sp, Rightarrow, Sp, Frac,Grp(F.Id("T")),Grp(F.Id("X"),Caret,D(2)),Eq,F.Id("H"),Open,F.Id("z"),Comma,F.Id("s"),Close,Comma,Quad,Sp,
                    Frac,Grp(F.Id("C"),Underscore,D(3)),Grp(F.Id("X"),Caret,D(3)),Eq,F.Id("a"),F.Id("r"),Caret,D(3),Plus,F.Id("b"),F.Id("s"),Caret,D(3),
                    End,Grp(F.Id("aligned"))))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("The two decay rates are U=ρ and V=ρη. Their first and second weighted power sums are X=aU+bV and Y=aU²+bV². Subtracting the squared first sum yields mY−X²=ab(U−V)². Physical ordering selects D=U−V, including D=0 when η=1. Solving the first sum and this difference gives U and V. The four feasibility inequalities ensure a real difference, U>0, V≥0 and U≤1. Conversely the recovered U,V reproduce both moments. At η=0 the lower rate V is zero. Dividing the difference and both recovered rates by X yields z,r,s and the normalized quadratic and cubic readings.")),
                    Paragraph(Text("For the concrete Haar-installation experiment with six primes and 64 gate addresses, each candidate route and preparation gives its own a,b and third-moment coefficients. Comparing their predicted higher readings is a separate application of this inverse. The source computes the separation of complete ordered click distributions for those specific coefficient sets. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7336987798"))),
                DescribeRole.Theorem))));
}
