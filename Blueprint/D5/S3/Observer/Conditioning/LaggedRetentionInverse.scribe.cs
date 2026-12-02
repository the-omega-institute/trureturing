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
            Paragraph(Text("Fix known a,b>0. The mathematical inputs to the inverse are the two-channel lag law Cₖ=ρᵏ(a+bηᵏ) for k≥1 and the cubic readout T=ρ²H(1−η,η), where H(u,v)=h₀u²+2h₁uv+h₂v². The installation and height retention rates satisfy 0<ρ≤1 and 0≤η≤1. The theorem accepts arbitrary real h₀,h₁,h₂.")),
            Paragraph(Text("For a stationary click experiment realizing these inputs, let I and H have product stationary law. The installation and height use independent retain-or-redraw chains. Across times and coordinates the retention coins, stationary redraws and initial states are jointly independent, with emissions independent given the hidden trajectory. Let g(I,H) be the conditional click probability minus its stationary mean. Require E_I[g(I,h)]=0 for each sampled height h, up to a set of stationary measure zero. Write q(I)=E_H[g(I,H)], a=E[q²] and a+b=E[g²]. An intervening installation redraw makes the endpoint product average zero conditional on heights. Given installation retention throughout, the endpoint product has expectation a+b if the height also survives and a otherwise. This yields the two-channel lag formula.")),
            Paragraph(Text("For three consecutive centered emissions, an installation redraw in either gap isolates an endpoint installation and its conditional mean vanishes at that height. If the installation survives both gaps, the four height-retention patterns give h₀=E[q³], h₁=E[g²q] for either one retained gap, and h₂=E[g³]. Their probabilities give H(1−η,η). The use of independent Bernoulli emission randomness conditional on the full trajectory permits replacing products of centered clicks at different times by products of g.")),
            Paragraph(Text("Write X=C₁, Y=C₂ and m=a+b. Set D=√((mY−X²)/(ab)), taking the real square root to be zero on negative input, as in Lean. The discriminant inequality below excludes every such input. The feasibility test Φ(X,Y) is the conjunction X>0, X²≤mY, aD≤X and X+bD≤m. Define U=(X+bD)/m and V=(X−aD)/m. On the feasible region U is positive. The fitted rates are F(X,Y)=(U,V/U). Define z=D/X, r=(1+bz)/m and s=(1−az)/m there. The three displayed normalized readings Y/X², T/X² and C₃/X³ are asserted for every pair satisfying Φ(X,Y). In the display P(X,Y) denotes the set of physical rate pairs with first lag X and second lag Y.")),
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
                    Paragraph(Text("The six-prime, 64-address experiment motivates the question of distinguishing routes after fitting their retention rates. The inverse here applies to each candidate route after its coefficients and model laws have been supplied. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7336987798"))),
                DescribeRole.Theorem))));
}
