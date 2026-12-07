using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery;

internal sealed class BinaryRandomUnitaryChannelDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Recovery/BinaryRandomUnitaryChannel";
    private static LibraryNoteRef RecoverySource => LibraryNoteRef.Create(
        "D5/L/Resource/fletchershorwin2007optimumrecovery");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Canonical overlap and actual CPTP realization of binary random-unitary channels.",
            "evidence-not-specified-by-formal-manifest"),
        H("Canonical fidelity of a binary random-unitary channel"),
        Blocks(
            Entry("reference", "canonical_reference", "Normalized untouched reference",
                "For every positive code dimension d, the canonical rank-one vector state has trace one. Tracing out the first, system factor leaves I/d on the second, reference factor."),
            Entry("kraus-overlap", "canonical_overlap_kraus", "Canonical Kraus trace identity",
                "On a nonzero code, the first-factor Kraus map tensored with the identity acts on the canonical rank-one state. "
                + "Each overlap amplitude is the Kraus trace divided by d. The overlap is the sum of squared moduli, with the reference left untouched and without rescaling the output trace."),
            Entry("binary-action", "binaryChannel_action", "Actual binary CPTP channel",
                "For real nonnegative weights p and q summing to one, square-root-weighted unitary Kraus matrices define a CPTP channel. Its action on every code matrix X is p UXU† + q VXV†."),
            Entry("binary-score", "binary_score_kraus", "Trace score after an actual CPTP decoder",
                "For d positive, an actual CPTP decoder D with Kraus matrices Kₐ acts after the binary channel. The score is the sum over a of p|tr(KₐU)|² + q|tr(KₐV)|² divided by d². The Kraus action hypothesis holds on every code matrix."),
            Entry("diagonal-optimum", "diagonal_binary_unitary_optimal", "One diagonal unitary bounds every decoder",
                "When the branches are the identity and a diagonal unitary, completeness of an arbitrary decoder bounds the norm of each vector of diagonal Kraus entries by one. The scalar optimizer realizes the resulting bound as a diagonal unitary CPTP channel."),
            new DocumentBlock.Section(H("Controlled bond encoders and exact regional recovery"), Blocks(
                Paragraph(Text(
                    "For a controlled bond encoding |i⟩ ↦ |i⟩ ⊗ |Bᵢ⟩ of a logical qubit, "
                    + "retain the matter label and one bond system a, and discard its complement b. "
                    + "Set T = Tr_b |B₁⟩⟨B₀| and κ = ‖T‖₁. For the diagonal logical prior "
                    + "(1−p,p), the optimal entanglement fidelity is "
                    + "(1−p)²+p²+2p(1−p)κ over all CPTP decoders.")),
                Paragraph(Text(
                    "Expand the reference purification √(1−p)|00⟩+√p|11⟩ against the decoded "
                    + "state. Each decoded population term is bounded by one. The cross term "
                    + "pairs T with the matter off-diagonal block of the decoder's adjoint "
                    + "applied to a logical matrix unit. That block has operator norm at most "
                    + "one because a unital completely positive adjoint is an operator-norm "
                    + "contraction. Its pairing therefore has modulus at most ‖T‖₁. "
                    + "If T = UΣV†, apply VU† to a controlled on matter one, leave the zero "
                    + "branch fixed, then discard a. The populations are exact and the "
                    + "coherence multiplier is Tr(VU†T) = κ for every prior.")),
                Paragraph(Text(
                    "Lozano's two-bond encoder has right bond √(3/5)|00⟩+√(2/5)|11⟩ and "
                    + "left Bell bond. Put s = sin(π/4), c = cos(π/4) and m = 2√6/5. "
                    + "On the two retained regions M a_L and M a_R, the corresponding "
                    + "off-diagonal transition operators are the matrices [[1,0],[ism,c]]/2 "
                    + "and (1+c) diag(3/5,2/5)/2. In the coupled branch the unchanged "
                    + "left amplitudes are |00⟩ and c|11⟩, while is|10⟩ multiplies "
                    + "the right bond with both right spins flipped. The right overlap of "
                    + "the flipped and original bonds is m. These three amplitudes give "
                    + "the displayed partial traces and single-leg Bloch radii p s m "
                    + "and (1−p s²)/5.")),
                Paragraph(Text(
                    "The two single-leg entropies cross exactly at p = 2/(1+4√3). "
                    + "Below this population the right leg has smaller entropy. "
                    + "The left trace norm is √((1+c)²+s²m²)/2 and the right norm is "
                    + "(1+c)/2, so the left region gives strictly greater optimal "
                    + "fidelity for every 0 < p < 1. This comparison specifies two different "
                    + "retained regions and a reference-preserving fidelity objective. "
                    + "The construction of competing cuts for one common retained region "
                    + "remains a separate geometrical problem.")))),
            new DocumentBlock.Section(H("Equal pure-output spectra with unequal recoverability"), Blocks(
                Paragraph(Text(
                    "For a qubit input and a qubit complement, suppose the retained "
                    + "pure-output entropy is constant over logical pure states. Write the "
                    + "complementary Bloch map as b+Tu. Purity of the joint output gives "
                    + "the same nonzero spectrum on each side. Constancy of ‖b+Tu‖² on "
                    + "the unit sphere forces Tᵀb = 0 and TᵀT = s²I. Thus the complement "
                    + "is constant or is unitarily equivalent on its output to signed "
                    + "depolarization xI with x = ±s, where complete positivity requires "
                    + "−1/3 ≤ x ≤ 1.")),
                Paragraph(Text(
                    "The constant complement allows exact decoding. For signed depolarization, "
                    + "its normalized Choi eigenvalues are p₀=(1+3x)/4 and "
                    + "p₁=p₂=p₃=(1−x)/4. The optimal Bell fidelity from the retained "
                    + "side is (Σᵢ√pᵢ)²/4. By purification duality this optimum is the "
                    + "maximum squared root fidelity of the complementary reference state "
                    + "to I/2 ⊗ σ. Pauli twirling preserves the complementary Choi state "
                    + "and averages σ to I/2. Concavity of root fidelity therefore "
                    + "gives the optimum at I/2. The formula has an attaining decoder "
                    + "on the canonical Pauli dilation. If the dilation outputs "
                    + "Σᵢ√pᵢ|i⟩_A σᵢ|ψ⟩_b, map |i⟩_A to the Bell basis "
                    + "(σᵢ†⊗I)|Φ⟩ of decoded output and discarded memory. The resulting "
                    + "Kraus trace sum gives the same optimum. Stinespring support "
                    + "isometries transfer that decoder to any other retained dilation.")),
                Paragraph(Text(
                    "In Lozano's cyclic three-Pauli coupling, the complementary Bloch "
                    + "map after an output Pauli rotation has depolarizing parameter "
                    + "x = [1−2cos(2√3 ε−π/3)]/3. At ε = π/(6√3) and "
                    + "ε = 5π/(12√3) it equals −1/3 and +1/3. At both couplings "
                    + "every pure logical input has retained spectrum (2/3,1/3,0,0). "
                    + "The optimal Bell fidelities are 3/4 and (2+√3)/4. "
                    + "The complete collection of pure-output eigenvalues therefore "
                    + "leaves a recoverability ambiguity even in this fixed encoder family.")))))));

    private static DocumentBlock Entry(string id, string name, string title, string body) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(RecoverySource),
            Blocks(Paragraph(Text(body))), DescribeRole.Theorem);
}
