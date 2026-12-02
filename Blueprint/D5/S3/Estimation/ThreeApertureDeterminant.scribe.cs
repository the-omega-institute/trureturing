using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Estimation;

internal sealed class ThreeApertureDeterminantDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "When do three aperture levels distinguish sharing from the unknown aperture in a finite height law?",
        H("The determinant of three aperture readings"),
        Blocks(
            Paragraph(Text("At aperture a+i d a height y gives binary success probability y/(y+a+i d). Let Rᵢ be its mean under a finite probability law w on nonnegative heights. The aperture and its increment are positive. With probability κ the three settings share a single sampled height. Otherwise their heights are independent draws from the same law. The regime is selected independently of the heights. Conditional on the selected heights and regime, the three Bernoulli draws are independent and use the success probabilities above. Under this model the two covariance equations for the unknowns κ and κa/d have rows ((1−R₀)Rᵢ, −(R₀−Rᵢ)/i) for i=1,2. Their determinant is Δ=(1−R₀)[R₂(R₀−R₁)−R₁(R₀−R₂)/2]. The source also treats general positive random heights. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7318021642")),
            Paragraph(Text("Set H(y)=(y+a)(y+a+d)(y+a+2d), vᵢ=wᵢyᵢ/H(yᵢ), and S=ΣᵢΣⱼ vᵢvⱼ(yᵢ−yⱼ)². Write P for the presence of two distinct strictly positive heights with strictly positive weights. The support may also contain zero, and several indices may carry the same height.")),
            Describe.Lean(
                DescribeId.Create("calibration-square"), DeclarationHandle.Create("D5/S3/Estimation/ThreeApertureDeterminant.determinant_calibration"),
                H("A squared-difference formula and the exact nonsingularity criterion"),
                StatementSource.FromAuthor(Disp(Seq(Delta,Sp,Eq,Sp,F.Id("K"),Sp,F.Id("S"),Sp,Land,Sp,Open,
                    Num(0),Sp,Lt,Sp,Delta,Sp,Iff,Sp,F.Id("P"),Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Here K=(1−R₀)d²/2. It is positive because every height has success probability below one and the weights have unit mass. Using the atom weights vᵢ, form the three moments B=Σᵢvᵢ, M=Σᵢvᵢyᵢ and T=Σᵢvᵢyᵢ². Multiplying each aperture denominator out gives R₀=T+(2a+3d)M+(a+d)(a+2d)B, R₁=T+(2a+2d)M+a(a+2d)B, and R₂=T+(2a+d)M+a(a+d)B. Substitution leaves Δ=(1−R₀)d²(BT−M²), while expanding the squares gives S=2(BT−M²).")),
                    Paragraph(Text("Every summand in S is nonnegative. A pair contributes strictly positively precisely when both weights and both heights are positive and the heights differ. Thus a distribution supported on zero and a single positive height can be nonconstant and still have singular pair equations. For equal weights at heights 1 and 2 with a=2 and d=1 the determinant is 7/172800. Singularity concerns these two pair-covariance equations. Higher-order observations can carry additional information. When the rows are nonsingular the two covariance equations determine κ and κa/d, and for κ>0 their ratio recovers a/d. A known d then gives a."))),
                DescribeRole.Theorem))));
}
