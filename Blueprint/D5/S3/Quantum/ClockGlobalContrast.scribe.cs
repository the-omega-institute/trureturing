using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum;

internal sealed class ClockGlobalContrastDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Observer/gieselsathe2026interactingclocks");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The finite-dimensional maximum squared contrast of a capped covariant clock at a prescribed period.",
        H("Sharp periodic clock contrast"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("sharp-global-trace-square"),
                DeclarationHandle.Create("D5/S3/Quantum/ClockGlobalContrast.isGreatest_trace_sq"),
                H("Attained global maximum at a prescribed positive period"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let ι index a finite-dimensional complex energy eigenbasis and let e(i) "
                        + "be the angular energy E(i)/ℏ with ℏ > 0. Fix T > 0. Write the effect seed as "
                        + "A = I + Q with Q Hermitian and impose the spectral cap 0 ≤ A ≤ 2I, or "
                        + "equivalently positive semidefiniteness of I + Q and I − Q. The covariant orbit "
                        + "is U(t) A U(t)† with U(t) diagonal and entries exp(−it e(i)). "
                        + "Require T to be a period of the effect orbit and its average with respect to "
                        + "dt/T over [0,T] to be I.")),
                    Paragraph(Text("Contrasts(e,T) is the set of real values Re Tr(Q²) over all these "
                        + "admissible Q. For Hermitian Q this is its squared Hilbert–Schmidt norm. "
                        + "For each distinct return phase z = exp(−iT e(i)), let N_z be the number "
                        + "of indices with that phase and M_z the largest multiplicity of an exact "
                        + "angular energy within that sector. The value optimalContrast(e,T) is the "
                        + "sum over z of 2 min(⌊N_z/2⌋, N_z − M_z). IsGreatest asserts both "
                        + "the bound for every admissible Q and attainment by an admissible Q.")),
                    Paragraph(Text("ClockPeriodReduction.periodic_normalized_iff reduces the orbit "
                        + "constraints to vanishing between distinct return phases and identity "
                        + "compression of A on each exact-energy eigenspace. Within each phase "
                        + "sector, SharpClockSector gives the bound and attains it by swaps on "
                        + "disjoint pairs of unequal energies. The direct sum is admissible and "
                        + "its squared contrast adds across sectors.")),
                    Paragraph(Text("Giesel–Sathe, Section IV.C, “Qubit clock coupled to a qubit system,” "
                        + "gives a dressed effect for the interacting two-qubit model and leaves "
                        + "the interacting periodic case for future work. The Lean theorem "
                        + "optimizes over all seeds satisfying the stated finite-dimensional constraints.")),
                    Paragraph(Text("In the separate analytic two-qubit example, take ℏ, ω > 0 and "
                        + "ζ = √((ℏω)² + α²). At β = ℏω − ζ and 0 < ζ − ℏω < ℏω/4, "
                        + "the level 2ℏω and the zero doublet share a return phase at T = 2π/ω. "
                        + "The other energy level has a different return phase. Pairing 2ℏω "
                        + "with one zero-energy vector gives an alternative seed with contrast "
                        + "two. On that zero-energy input, the Born clock density is uniform and "
                        + "the square-root conditioning rule of Eq. (14), followed by tracing out "
                        + "the clock, gives time-dependent system coherence. The contrast "
                        + "theorem concerns the effect seed. The coherence calculation uses the "
                        + "two-qubit subsystem split and the specified conditional update."))),
                DescribeRole.Theorem),
            new DocumentBlock.Section(H("Optimal deterministic recovery with a finite clock"), Blocks(
                Paragraph(Text(
                    "Fix a finite logical system with an energy eigenbasis "
                    + "indexed by i, of energies eᵢ. A finite independent "
                    + "clock starts in a pure state ψ. Let a(k)=‖Pₖψ‖ at "
                    + "clock energy k and zero elsewhere. The record keeps "
                    + "every block of the joint total-energy pinching of "
                    + "ρ⊗|ψ⟩⟨ψ|. For this finite spectrum, pinching is "
                    + "the Cesàro average of the joint time action. "
                    + "Set Gᵢⱼ=Σ_q a(q−eᵢ)a(q−eⱼ) over total energies q. "
                    + "The minimum half-diamond error to the logical "
                    + "identity over deterministic CPTP decoders is "
                    + "1−min_{p∈Δ} pᵀGp, where Δ is the probability simplex. "
                    + "The continuum detection-time question in "),
                    Ref("D5/L/Observer/simmons2026conditional"), Text(
                    " supplies related observer context.")),
                Paragraph(Text(
                    "For each q let W_q send logical basis vector i to "
                    + "that vector tensored with the normalized clock "
                    + "component of energy q−eᵢ whenever it is occupied, "
                    + "and to zero otherwise. The sector Kraus operator "
                    + "is W_q diag_i a(q−eᵢ). The decoder reverses W_q "
                    + "on its image and then forgets q. Sending the unused "
                    + "orthogonal complement to a fixed state extends it "
                    + "to a CPTP map. Its effective channel multiplies "
                    + "matrix entries by G.")),
                Paragraph(Text(
                    "For a pure input with reference write |v⟩=Σᵢ|i⟩|vᵢ⟩ "
                    + "and pᵢ=‖vᵢ‖². In the orthonormal vectors obtained by "
                    + "normalizing its nonzero terms the output difference "
                    + "is M_p=diag(√p)(11ᵀ−G)diag(√p). It is traceless "
                    + "and is a rank-one positive semidefinite matrix "
                    + "minus a positive semidefinite matrix. Its half-trace "
                    + "norm is therefore its largest eigenvalue. Write "
                    + "B=11ᵀ−G. Since B is entrywise nonnegative, a largest "
                    + "Rayleigh vector u can be chosen nonnegative. The "
                    + "vector xᵢ=√pᵢuᵢ has sum at most one by Cauchy–Schwarz, "
                    + "so xᵀBx≤max_{r∈Δ} rᵀBr. Equality follows with "
                    + "p=r and u=√r at a maximizing r. To see that pure "
                    + "states with arbitrary references suffice for this "
                    + "diamond norm, embed a test X as the off-diagonal "
                    + "blocks X/2 and X*/2 on a doubled reference. This "
                    + "preserves the input and output trace norms. Then "
                    + "the Jordan and spectral decompositions reduce to "
                    + "pure states by the trace-norm triangle inequality.")),
                Paragraph(Text(
                    "For any decoder with Kraus operators R_b test the "
                    + "output on |v_p⟩=Σᵢ√pᵢ|i,i⟩. In sector q the "
                    + "passing amplitude vector over b is "
                    + "Σᵢ pᵢa(q−eᵢ)⟨i|R_bW_q|i⟩. For each occupied i "
                    + "the vector of matrix elements has norm at most one "
                    + "by trace preservation. Its squared norm, summed "
                    + "over q after the triangle inequality in each "
                    + "sector, is at most pᵀGp. The ideal state passes "
                    + "the test with probability one. This lower bound "
                    + "matches the Schur decoder's worst-case error.")),
                Paragraph(Text(
                    "Individual entries ρᵢⱼ are determined by the exact "
                    + "record precisely when Gᵢⱼ>0. One sector then has "
                    + "a nonzero factor a(q−eᵢ)a(q−eⱼ) and can be inverted "
                    + "for that entry. Otherwise a small Hermitian off-"
                    + "diagonal change at the maximally mixed input is "
                    + "invisible. For e=(0,1,3) and a uniform coherent "
                    + "clock on those energies, G has off-diagonals 1/3. "
                    + "Every entry is visible, and the minimum error is "
                    + "4/9 by the uniform logical probability vector. "
                    + "Perfect recovery requires G=11ᵀ. Equality of two "
                    + "shifted unit amplitude vectors would make a finite "
                    + "nonempty support invariant under their energy "
                    + "difference. Therefore perfect recovery holds "
                    + "exactly for a scalar logical generator.")),
                Paragraph(Text(
                    "The clock state can also be optimized for a fixed "
                    + "finite hardware spectrum. Let Tᵢ shift a column "
                    + "of clock amplitudes into total-energy coordinates "
                    + "by eᵢ, and B_p=(ΣᵢpᵢTᵢ)*(ΣᵢpᵢTᵢ). Then the "
                    + "optimal error is 1−min_{p∈Δ} λ_max(B_p). To see "
                    + "this, replace aa* by a positive matrix X of trace "
                    + "one. The expression Tr(B_p X) is linear in X and "
                    + "convex in p, being the squared Hilbert–Schmidt "
                    + "norm of (ΣᵢpᵢTᵢ)√X. Finite-dimensional convex "
                    + "minimax interchanges the maximum over X and minimum "
                    + "over p. Since B_p has nonnegative entries and "
                    + "|Xₖₗ|≤√(XₖₖXₗₗ), the amplitude vector aₖ=√Xₖₖ "
                    + "dominates X for every p. It is an attainable pure "
                    + "clock, so lifting loses no performance. A mixed "
                    + "clock can be purified by a reference with trivial "
                    + "generator. Giving it to the decoder cannot "
                    + "increase the minimum error. The purified clock "
                    + "has the original energy probabilities, also "
                    + "realizable by a pure state on the original clock.")),
                Paragraph(Text(
                    "For a regional encoding channel N with CPTP left "
                    + "inverse Q, assume separately that N intertwines "
                    + "the specified logical and regional time actions. "
                    + "The physical invariant record is then the logical "
                    + "record followed by N on the region factor. Applying "
                    + "Q recovers the logical record, so their optimal "
                    + "errors agree. Regional reversibility alone leaves "
                    + "the intertwining condition unconstrained. A clock "
                    + "state commuting with its energy, including a Gibbs "
                    + "state, factors out after twirling and leaves the "
                    + "logical energy pinching. The finite formula uses "
                    + "explicit generators and a record retaining all "
                    + "total-energy sectors.")))),
            new DocumentBlock.Section(H("Vacuum divergence of translated conditional effects"), Blocks(
                Paragraph(Text(
                    "For Simmons's Eq. (54), use the Minkowski vacuum "
                    + "representation, a bounded observation interval I₀ "
                    + "of positive length and a nonzero positive local "
                    + "effect A. Let Ω be the time-invariant vacuum, "
                    + "separating for the bounded local algebras. Write "
                    + "B(J)=∫_J α_s(A) ds and T(J)=T_{I₀}(J) for the "
                    + "normalized local effect of Section V. For Borel "
                    + "J⊆I₀ set μ(J)=⟨Ω,T(J)Ω⟩. The measure μ is "
                    + "equivalent to Lebesgue measure on I₀.")),
                Paragraph(Text(
                    "A null J has B(J)=0 and hence T(J)=0. If J has "
                    + "positive measure, vacuum invariance gives "
                    + "⟨Ω,B(J)Ω⟩=|J|⟨Ω,AΩ⟩>0. B(J)≤B(I₀), and the "
                    + "normalization in Section V gives "
                    + "B(I₀)^(1/2) T(J) B(I₀)^(1/2)=B(J). "
                    + "This identity also follows from the regularized "
                    + "inverse square root and the fact that B(J) is "
                    + "supported on the support of B(I₀). Thus T(J) "
                    + "is a nonzero positive operator in the bounded "
                    + "local algebra. Separation gives μ(J)>0. Its "
                    + "scalar Radon–Nikodym derivative f is finite and "
                    + "strictly positive almost everywhere on I₀.")),
                Paragraph(Text(
                    "Take the identity input in Eq. (54). Smear over "
                    + "t₀∈J and integrate translations in [−R,R]. This "
                    + "gives the bounded positive weak integral of "
                    + "T_{I₀+t}(J+t)⊗I. By Eq. (26) each integrand "
                    + "has expectation μ(J) on Ω⊗Ω, so the truncated "
                    + "expectation equals 2R μ(J). It diverges for "
                    + "every positive-measure J as R grows. The scalar "
                    + "density of that expectation is 2R f(t₀), which "
                    + "diverges at almost every t₀ in I₀. This rules out "
                    + "the full-space bounded weak map at the identity "
                    + "input and gives a divergence test without assuming "
                    + "a bounded operator-valued POVM density.")),
                Paragraph(Text(
                    "At a time where the bounded weak derivative of T "
                    + "exists, its sandwich by B(I₀)^(1/2) equals "
                    + "α_{t₀}(A) by strong continuity. The derivative "
                    + "is positive and local by weak closure. Since "
                    + "the sandwich is nonzero, vacuum separation gives "
                    + "a positive pointwise expectation and the same "
                    + "divergence. The proof uses the invariant-vacuum "
                    + "argument of Section II for the translated window "
                    + "family in the Minkowski representation.")))),
            new DocumentBlock.Section(H("Finite form domains of translated conditional effects"), Blocks(
                Paragraph(Text(
                    "For a bounded positive effect E and strongly continuous unitary group U, let "
                    + "D consist of x for which the integral of ‖E^(1/2)U(t)x‖² over the real line "
                    + "is finite. Let P_λ project onto the vectors on which U(t) acts by exp(−iλt). "
                    + "The rephased time average converges strongly to P_λ. By Cauchy–Schwarz its "
                    + "image under E^(1/2) has squared norm at most the full integral divided by 2R. "
                    + "Thus D lies in ker(E^(1/2)P_λ). A stationary vector with positive response "
                    + "makes this kernel proper. For every positive-measure outcome J, the local "
                    + "vacuum argument supplies such a vector at identity input in Eq. (54). "
                    + "The positive integral therefore has a nondense finite form domain. "
                    + "Brunetti and Fredenhagen, Section II, give the general separation of "
                    + "finite-duration, divergent and dark sectors.")),
                Paragraph(Text(
                    "Simmons's Eqs. (45)–(46) identify the invariant common dark subspace with the "
                    + "kernel of the integrated detector and give its complementary projection as "
                    + "the full-window effect p. Use positive outcome smearings at identity input "
                    + "and translations in [−R,R]. For a finite Borel partition of the whole window, "
                    + "the cutoff effects sum to 2R(p⊗I), so their joint finite domain is ker(p⊗I). "
                    + "In the vacuum representation with forward-cone spectrum and bounded-energy "
                    + "Reeh–Schlieder separation, an energy cutoff of a nonzero dark vector would "
                    + "be a nonzero separating vector annihilated by the local detector, contradicting "
                    + "Witten, Sections 2.3–2.4. Here p=I and the joint finite domain is {0}.")))))));

    private static Formula Statement()
    {
        var index = F.Id("iota");
        var energy = F.Id("e");
        var period = F.Id("T");
        var reals = Seq(Mathbb, Grp(F.Id("R")));
        var greatest = Call("IsGreatest", Call("Contrasts", energy, period),
            Call("optimalContrast", energy, period));
        var positivePeriod = new Formula.Relation(D(0), FormulaRelationOperator.LessThan, period);
        return All("iota", F.Id("Type"), Seq(
            OpenBracket, Call("Fintype", index), CloseBracket, Sp,
            OpenBracket, Call("DecidableEq", index), CloseBracket, Sp,
            All("e", new Formula.TypeArrow(index, reals),
                All("T", reals, new Formula.Logic(positivePeriod, FormulaLogicOperator.Implies, greatest)))));
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
}
