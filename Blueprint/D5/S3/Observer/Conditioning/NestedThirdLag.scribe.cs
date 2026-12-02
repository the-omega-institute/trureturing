using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class NestedThirdLagDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "When two retention models fit the same normalized first and second lag, which observation distinguishes their calibrations?",
        H("Strict order of the third lag for nested calibrations"),
        Blocks(
            Paragraph(Text("A calibration assigns mass a to an upper node r and mass m−a to a lower node s, where r≥s≥0. Write Mₖ=arᵏ+(m−a)sᵏ. A normalized fit at J has M₁=1 and M₂=J. Given a,m,J, put z=√((mJ−1)/(a(m−a))) and choose r=(1+(m−a)z)/m and s=(1−az)/m. For a covariance Cₖ=aρᵏ+(m−a)(ρη)ᵏ with C₁>0, the normalized nodes are r=ρ/C₁ and s=ρη/C₁. Thus J=C₂/C₁² and M₃=C₃/C₁³. For a physical retention model assume 0<ρ≤1 and 0≤η≤1. Conversely, the normalized fit gives ρ=C₁r and η=s/r, with r>0. At fixed C₁>0 check C₁r≤1 for both fits before comparing their raw covariances. For equal C₁ and C₂ their positive raw third-lag difference is C₁³ times the normalized difference. It tends to zero as C₁ tends to zero at fixed masses and J.")),
            Describe.Lean(DescribeId.Create("nested-third-lag"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/NestedThirdLag.nested_third_lag"),
                H("Strict separation on the closed second-moment interval"),
                StatementSource.FromAuthor(Disp(Seq(Begin,Grp(F.Id("aligned")),
                    Amp,D(0),Lt,F.Id("a"),Underscore,D(1),Lt,F.Id("a"),Underscore,D(2),Lt,F.Id("m"),Underscore,D(2),Lt,F.Id("m"),Underscore,D(1),Comma,RowBreak,
                    Amp,Frac,Grp(D(1)),Grp(F.Id("m"),Underscore,D(2)),Le,Sp,F.Id("J"),Le,Frac,Grp(D(1)),Grp(F.Id("a"),Underscore,D(2)),RowBreak,
                    Amp,Rightarrow,Sp,F.Id("M"),Underscore,Grp(D(3),Comma,D(2)),Lt,F.Id("M"),Underscore,Grp(D(3),Comma,D(1)),
                    End,Grp(F.Id("aligned"))))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Index 1 denotes the outer calibration and 2 the inner calibration. The displayed range gives a normalized fit for each using the explicit nodes above. The strict inequality holds both for these selected fits and for every pair of nonnegative, ordered node pairs having the prescribed first and second moments. At the lower endpoint the inner nodes coincide. At the upper endpoint the lower inner node is zero.")),
                    Paragraph(Text("Let r,s be the outer nodes and R,S the inner nodes. Weighted means give s≤1/m₁<1/m₂≤R. Expanding the second moments about s gives a₁(r−s)²=a₂(R−s)²+(m₂−a₂)(S−s)²+(m₁−m₂)s². Since a₁<a₂ and R>s, this forces r>R.")),
                    Paragraph(Text("The cubic P(x)=(x−s)²(x−R) vanishes at the outer lower node and the inner upper node. It is positive at r and nonpositive at S. Its quadratic and linear terms cancel between the two fits. Recovering the third moments adds (m₁−m₂)s²R, which is nonnegative. The same argument applies at both endpoints.")),
                    Paragraph(Text("The six-prime route experiment compares four calibrations using these normalized lagged covariances. The measured interval nesting, numerical margins and sample requirements are recorded in the book experiment. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7337491192"))),
                DescribeRole.Theorem))));
}
