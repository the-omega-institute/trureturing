using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.PredictionDepth;

internal sealed class FiniteTimeObserverMonotonicityDocument
    : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Longer Heisenberg observation enlarges the visible span and shrinks its orthogonal residual.",
        H("Finite-Time Observer Monotonicity"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("finite-time-observer-monotonicity"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/PredictionDepth/FiniteTimeObserverMonotonicity."
                        + "finite_time_observer_monotonicity"),
                H("Visible spaces grow while orthogonal residuals shrink"),
                StatementSource.FromAuthor(TheoremFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The carrier is the canonical real Hermitian matrix space. At horizon n, "
                            + "the visible space is constructed as the real span of the identity "
                            + "and every effect after a Heisenberg iterate t with t < n.")),
                    Paragraph(Text(
                        "Each generator at horizon n is also a generator at horizon n+1, so the "
                            + "first public clause includes the smaller visible span in the larger "
                            + "one. Orthogonal complementation reverses that inclusion for the "
                            + "second public clause.")),
                    Paragraph(Text(
                        "The theorem uses the source's finite-time test directly and introduces no "
                            + "parallel visible-space or residual definition."))),
                DescribeRole.Theorem),
            new DocumentBlock.Section(H("Sharp fixed-time sampling of exceptional Jordan chains"), Blocks(
                Paragraph(Text(
                    "Let A be nilpotent and b a unit probe. The surviving channel "
                    + "uses K(t)=exp(−Γt) exp(tA) and records the erased weight "
                    + "1−‖K(t)b‖² in an orthogonal flag. If Γ bounds the top "
                    + "eigenvalue of the Hermitian part of A, K is contractive. "
                    + "At each selected time the survival block determines a "
                    + "scaled ray. If the probe has Krylov order r, the r vectors "
                    + "b, Ab, …, A^(r−1)b are independent. At any r distinct "
                    + "times the Vandermonde determinant therefore gives r "
                    + "independent output rays. More generally any s+1 distinct "
                    + "times with s<r give s+1 independent rays, while an "
                    + "order-s model places all its rays in one s-dimensional "
                    + "space. Known time zero supplies one ray, so at most s−1 "
                    + "positive times can be blind to an order-s versus "
                    + "order-r comparison.")),
                Paragraph(Text(
                    "The positive sample count is sharp under fixed dissipation. "
                    + "Fix r≥3 and any r−2 positive times τⱼ, allowing repetitions "
                    + "to prescribe contact orders. In dimension r send eᵢ to "
                    + "eᵢ₊₁ for i≤r−2. On the final two coordinates use the block "
                    + "Eθ=[[i sin θ cos θ, cos² θ],[sin² θ, −i sin θ cos θ]]. "
                    + "Its square is zero and the Hermitian part of the entire "
                    + "matrix is half the path adjacency. The common damping "
                    + "Γ>1 makes the evolution contractive. At θ=0 the partition "
                    + "is (r−1,1). For 0<θ≤π/2 the image Aθ^(r−1)e₁ is "
                    + "Eθeᵣ₋₁≠0, so the partition is (r).")),
                Paragraph(Text(
                    "Let p(t)=t∏ⱼ(t−τⱼ). Choose bᵣ=0 and "
                    + "bᵣ₋ₖ=k! times the t^k coefficient of p for 1≤k≤r−1. "
                    + "Normalize the probe and divide p by the same norm. "
                    + "The coefficient b₁ is nonzero. The first r−2 coordinates "
                    + "feed the final block along eᵣ₋₁. The square-zero identity "
                    + "gives Aθ^k b−A₀^k b=bᵣ₋ₖ Eθeᵣ₋₁ for 1≤k≤r−1. "
                    + "Consequently the surviving amplitude difference before "
                    + "damping is p(t)Eθeᵣ₋₁. Each listed time has identical "
                    + "complete flagged output along the whole path. At every "
                    + "other positive time and 0<θ≤π/2 the last coordinate "
                    + "reveals the change. The common dissipation is fixed "
                    + "across all schedules, while the probe depends on the times. "
                    + "The lower bound concerns a predetermined schedule.")),
                Paragraph(Text(
                    "At θ=π/2 write a for the reference survival probability "
                    + "and c=exp(−2Γt)|p(t)|² for the probability in the new last "
                    + "coordinate. The reference surviving vector has no such "
                    + "component. The root fidelity of flagged outputs is "
                    + "a+√((1−a)(1−a−c)), since the surviving vectors have "
                    + "overlap a and the erasure flags are orthogonal to them. "
                    + "Its deficit lies between c/2 and c. Measuring the new "
                    + "coordinate gives a detection event with probability c "
                    + "and zero reference background. Multiplicativity of root "
                    + "fidelity and the fidelity bound on trace distance "
                    + "supply the converse for arbitrary collective readouts "
                    + "of independent copies. A fixed nontrivial error tolerance "
                    + "therefore requires order 1/c copies. A root of multiplicity "
                    + "m gives order |δt|^(−2m) under small detuning.")),
                Paragraph(Text(
                    "For exact reconstruction with a cyclic probe in dimension r, "
                    + "add one extra distinct time t*. At the first r times "
                    + "including zero, pick any phased representatives vⱼ "
                    + "of the damped output vectors and use v₀=b. Express "
                    + "v*=Σ αⱼvⱼ. Each Lagrange basis value lⱼ at t* is "
                    + "nonzero. Polynomial interpolation gives "
                    + "αⱼ/lⱼ=exp(−Γ(t*−tⱼ)) exp(i(φ*−φⱼ)) for the "
                    + "representative phases. The modulus and phase of the "
                    + "zero-time ratio fix Γ and φ*. They then align all the "
                    + "remaining samples. Vandermonde inversion yields the "
                    + "Krylov basis and A acts by shift with zero final image. "
                    + "This reconstruction uses the time evolution and the "
                    + "attenuated survival norms as physical inputs.")))),
            new DocumentBlock.Section(H("Sharp phase ambiguity for cyclic generator recovery"), Blocks(
                Paragraph(Text(
                    "The extra time in the reconstruction is necessary in the "
                    + "worst case, even with known common dissipation. Fix any "
                    + "r distinct times t₀=0,t₁,…,tᵣ₋₁ for r≥2. Let lᵢ be "
                    + "their Lagrange polynomials and set Mᵢⱼ=lᵢ′(tⱼ). "
                    + "Interpolation of lᵢ′ gives M l(t)=l′(t). With "
                    + "wᵢ=1/∏ⱼ≠ᵢ(tᵢ−tⱼ), let X be the diagonal matrix "
                    + "with entries w₀/wᵢ. Then x(t)=X l(t) starts at "
                    + "b=e₀ and solves x′=Ax with A=X M X⁻¹. Its sample "
                    + "vectors form a basis. The polynomial has degree at "
                    + "most r−1, so A is cyclic nilpotent.")),
                Paragraph(Text(
                    "For i≠j the Lagrange derivative is "
                    + "Mᵢⱼ=(wᵢ/wⱼ)/(tⱼ−tᵢ). Hence Aᵢⱼ=1/(tⱼ−tᵢ), "
                    + "and A has a diagonal Hermitian part H. Every diagonal "
                    + "unitary D with D₀₀=1 commutes with H. The generator "
                    + "DAD† has the same H and its sample vector at tⱼ is "
                    + "Dⱼⱼ x(tⱼ). The flagged outputs agree at all the "
                    + "given times, and nontrivial D gives a distinct A "
                    + "because all off-diagonal entries are nonzero. "
                    + "Choose a common Γ>λ_max(H) to realize both contractions. "
                    + "The time schedule is prescribed before the calibration "
                    + "is supplied. Combining with the reconstruction above "
                    + "gives a sharp count of r positive times when time zero is known.")),
                Paragraph(Text(
                    "For a given calibration the same argument gives an exact "
                    + "fiber test. Let Z collect any representatives of the "
                    + "undamped measured vectors at the r nodes, with Z₀=b, "
                    + "and put G=Z†Z. Then the fitting cyclic generators are "
                    + "exactly Z D M D† Z⁻¹ for diagonal unitary D, D₀₀=1, "
                    + "such that G(DMD†)+(DMD†)†G=2 Z†HZ. "
                    + "The condition is obtained by multiplying the shared "
                    + "Hermitian-part equation on the left by Z† and on "
                    + "the right by Z. Every phase solution gives the "
                    + "observed trajectory by interpolation. Distinct phase "
                    + "solutions give distinct generators, so uniqueness "
                    + "of the phase solution is equivalent to reconstruction "
                    + "from the r nodes for this calibration.")))))));

    private static Formula Call(string name, params Formula[] arguments)
    {
        var items = new List<Formula> { Operatorname, Grp(F.Id(name)), Open };
        for (var index = 0; index < arguments.Length; index++)
        {
            if (index > 0) items.AddRange([Comma, Sp]);
            items.Add(arguments[index]);
        }

        items.Add(Close);
        return Seq([.. items]);
    }

    private static Formula Arrow(Formula domain, Formula codomain) =>
        new Formula.TypeArrow(domain, codomain);

    private static Formula Apply(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);

    private static Formula Visible(
        Formula real,
        Formula dimension,
        Formula count,
        Formula horizon,
        Formula heisenberg,
        Formula effects)
    {
        Formula effect = F.Id("E");
        Formula time = F.Id("t");
        Formula index = F.Id("i");
        Formula iterate = Seq(
            Apply(Seq(heisenberg, Caret, Grp(time)),
                Apply(effects, index)));
        Formula generated = Seq(
            OpenBrace, effect, Sp, Mid, Sp,
            Exists, Sp, time, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp,
            index, InMacro, Sp, Call("Fin", Seq(count, Plus, D(1))), Comma, Sp,
            time, Sp, Lt, Sp, horizon, Sp, Land, Sp,
            effect, Sp, Eq, Sp, iterate, CloseBrace);
        return Call("span", real, Seq(
            Call("insert", Call("identityHermitian", dimension), generated)));
    }

    private static Formula TheoremFormula()
    {
        Formula natural = F.Id("Nat");
        Formula real = Seq(Mathbb, Grp(F.Id("R")));
        Formula dimension = F.Id("d");
        Formula count = F.Id("r");
        Formula heisenberg = F.Id("H");
        Formula effects = F.Id("E");
        Formula horizon = F.Id("n");
        Formula carrier = Call("HermitianSpace", dimension);
        Formula visible = Visible(real, dimension, count, horizon, heisenberg, effects);
        Formula next = Visible(
            real, dimension, count, Seq(horizon, Plus, D(1)), heisenberg, effects);

        return Disp(Seq(
            Forall, Sp, dimension, InMacro, Sp, natural, Comma, Sp,
            count, InMacro, Sp, natural, Comma, Sp,
            heisenberg, Colon, Sp, Call("LinearMap", real, carrier, carrier), Comma, Sp,
            effects, Colon, Sp, Arrow(Call("Fin", Seq(count, Plus, D(1))), carrier),
            Rightarrow, RowBreak, Grp(),
            Forall, Sp, horizon, InMacro, Sp, natural, Comma, Sp,
            visible, Sp, Subseteq, Sp, next, Sp, Land, Sp,
            Call("orthogonal", next), Sp, Subseteq, Sp,
            Call("orthogonal", visible), Dot));
    }
}
