using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.CayleyLaguerre;

internal sealed class CayleyThirdHarmonicSeparatorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which angular moment separates a finite zero sample from an anchored model?",
        H("A quantitative witness in the third complex moment"),
        Blocks(
            Paragraph(Text("Take a finite source on the unit circle and a model on three unit-circle nodes 1, u and v. The real weights of either sample may have either sign. Suppose the two total masses and the first two complex moments agree. The common mass may be zero. Once u and v are fixed, the projected discrepancy in the third moments equals a weighted sum over the source.")),
            Describe.Lean(DescribeId.Create("cayley-third-harmonic-separator"),
                DeclarationHandle.Create("D5/S3/Weil/CayleyLaguerre/CayleyThirdHarmonicSeparator.cayley_third_harmonic_separator"),
                H("A third-moment identity for matched unit-circle samples"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("separatorLaw"),Open,F.Id("reading"),Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Write Δm₃ for the source third moment minus the model third moment and V(z)=(z−1)(z−u)(z−v). The weighted source sum of |V|² equals −2 Re(conj(uv) Δm₃). Indeed, the Laurent expansion of |V|² on the unit circle has frequencies from −3 through 3. Mass and the first two moments cancel on subtraction. The model evaluates V to zero at all three support points. For nonnegative source weights the gap vanishes precisely when every phase carrying positive weight belongs to {1,u,v}. For each positive summand eᵢ one also has eᵢ strictly below the gap. Indeed, conj(z)V(z) only uses frequencies −1,0,1,2, so its weighted source sum is zero by moment matching. A nonzero term requires a second nonzero term. Both contribute positive energy.")),
                    Paragraph(Text("For a finite sample of nontrivial zeros ρ of classical zeta with nonnegative weights, the second part of the Lean statement accepts an explicit RiemannHypothesis input. The repository theorem riemannHypothesis in D5.S3.Zeros.GRH supplies this input and yields Re ρ=1/2. The pointwise equivalence in cayley_critical_line_zeta_criterion converts Re ρ=1/2 into unit modulus for the canonical Cayley coefficient z=(ρ−1)/ρ. This map omits 1 and sends different zeros to different phases. If three distinct zeros carry strictly positive weights, at least one of their phases differs from u and v. Its contribution pᵢ|z−1|²|z−u|²|z−v|² lies strictly between zero and the measured gap. Other sample entries may have zero weight.")),
                    Paragraph(Text("The comparison applies to each anchored model with the same total mass and the same first two complex moments as the source. The registration reads the complex third moment. For example, the nodes 1 and (−3±4i)/5 with weights 3/8, 5/16 and 5/16 have the same first two moments as the three opposite nodes with the same weights. The projected discrepancy is 96/25. Erasing the third moment on both samples sets the measured discrepancy to zero. Subtract the anchored sample from the opposite sample and compare the resulting signed source with the zero model. Both total masses and both lower moments now match at zero, while the gap is still 96/25."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cayley-moment-error-transfer"),
                DeclarationHandle.Create("D5/S3/Weil/CayleyLaguerre/CayleyThirdHarmonicSeparator.cayley_moment_error_transfer"),
                H("How errors in the first two moments affect detection"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("transferLaw"),Open,F.Id("reading"),Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("For a finite unit-circle source and model with real weights, fix unit anchors 1,u,v. Write s=1+u+v, d=uv, E for the unnormalized source sum Σ pᵢ|V(zᵢ)|², and G for the measured third-harmonic gap. If Δmₖ is the source moment minus its model value, E−G equals CΔm₀+2 Re(AΔm₁+BΔm₂), where Δm₀ is the source mass minus the model mass and C=1+|s|²+|u+v+uv|²+|uv|². The two remaining coefficients are A=−2 conj(s)−conj(d)s² and B=2 conj(d)s. This follows from the Laurent coefficients of |V|² before canceling the two lower moments. For equal masses, |s|≤3 gives |E−G|≤30|Δm₁|+12|Δm₂|.")),
                    Paragraph(Text("Both uniform coefficients are sharp separately, including when all exposures of both measures are strictly positive. To force thirty, put all three model anchors at 1 and place the source at −1. Then |E−G|=60, |Δm₁|=2 and Δm₂=0. To force twelve, take 0<c<1 and the three equally weighted model nodes 1 and c±i√(1−c²). Place source mass (2+c)/3 at 1 and (1−c)/3 at −1. The first moments agree, Δm₂=4(1−c²)/3 and the ratio |E−G|/|Δm₂| is 4(1+2c), which tends to twelve. The samples establishing these uniform constants are unit-circle observations.")),
                    Paragraph(Text("For a finite source of nonnegative weights and a signed model of the same total mass, take three distinct nontrivial zeta zeros of positive weight. The explicit RH input, supplied by riemannHypothesis in D5.S3.Zeros.GRH, puts their Cayley phases on the unit circle. They all avoid 1 and one avoids both other anchors, so some atom contributes positive energy. Write K=30|Δm₁|+12|Δm₂|. At zero budget E=G. For positive budget the two-sided residual satisfies |E−G|<K. Since E is positive, E≥K forces G>0 even when no single atom reaches the budget. Every positive atom eᵢ satisfies eᵢ−K<G, so a positive atom with eᵢ≥K implies G>0. At K=0 the cubic cancellation supplies a second positive atom. For K>0 the coefficient bounds are strict when |s|<3. At |s|=3 both model anchors equal 1. At least one positive phase differs from both 1 and −1. The real first- and second-moment discrepancies are strictly negative. Their coefficients −30 and 12 in the energy residual then give strict cancellation in both directions."))),
                DescribeRole.Theorem))));
}
