using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.TwistedGround.FiniteMode;

internal sealed class CompanionChargeReadoutDocument : IScribeDocumentDefinition
{
    private const string Owner =
        "D5/S3/VertexAlgebra/TwistedGround/FiniteMode/CompanionChargeReadout";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Companion Charge Readout",
        H("Companion Charge Readout"),
        Blocks(
            Paragraph(Text("Let H be any complete complex Hilbert space with Hilbert basis b. " +
                "Assign each basis index a label (m,e) in ZMod 3 squared. The label fibres " +
                "may have arbitrary multiplicity, including infinitely many energies and " +
                "spectators. A LabelShift supplies a linear isometric equivalence D, a " +
                "permutation of the basis indices, its exact coefficient action, and the " +
                "specified additive change of label. These are spectral and shift inputs. " +
                "The bounded multipliers use DiagonalHeat through BoundedStressFilters.")),
            Paragraph(Text("Write chi(t)=exp(2 pi i t/3). Define Q(m,e)=m e and let Z be the " +
                "diagonal multiplier chi(Q). The character C(j,k) has multiplier " +
                "chi(j m+k e). The electric shift De adds (0,1), while the magnetic shift " +
                "Dm adds (1,0). The companion readout is the ordered bounded word " +
                "Z* D* Z D, with the star denoting the Hilbert space adjoint.")),
            Describe.Lean(DescribeId.Create("twist-readouts"),
                DeclarationHandle.Create(Owner + ".twist_readouts"),
                H("Two characters from one cubic twist"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every such H, b and label family and every supplied " +
                    "De and Dm with these shifts, Z cubed is the identity. The two literal " +
                    "words satisfy Xe=Z* De* Z De=C(1,0) and " +
                    "Xm=Z* Dm* Z Dm=C(0,1). Thus Xe reads magnetic charge and Xm reads " +
                    "electric charge. The proof derives Q(s+(0,1))-Q(s)=m and " +
                    "Q(s+(1,0))-Q(s)=e, rather than assuming either readout phase."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("companion-commutators"),
                DeclarationHandle.Create(Owner + ".companion_commutators"),
                H("Separate negative companion phases"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every delta=(delta_m,delta_e) and every supplied " +
                    "isometric companion transfer V that subtracts delta from the label, " +
                    "Xe V Xe* V*=chi(-delta_m) I and Xm V Xm* V*=chi(-delta_e) I. " +
                    "These are equalities of bounded operators on H. In particular a " +
                    "diagonal transfer delta=(sigma,sigma) has the same negative phase " +
                    "in both separate loops. The negative sign comes from the direction " +
                    "of the companion shift. No ground state or finite multiplicity " +
                    "restriction occurs."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("joint-projector-certificate"),
                DeclarationHandle.Create(Owner + ".joint_projector_certificate"),
                H("Joint nine-return Fourier projection"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every target s=(s_m,s_e), jointFourier is " +
                    "one ninth of the sum over j,k in ZMod 3 of " +
                    "chi(-(j s_m+k s_e)) C(1,0)^(j.val) C(0,1)^(k.val). " +
                    "It equals the whole-space diagonal sector projection, whose " +
                    "coefficient is one exactly when the label is s and zero otherwise. " +
                    "The theorem also proves self-adjoint idempotence and operator norm " +
                    "at most one. Substituting the two derived rotation words gives the " +
                    "same nine-return formula in Xe and Xm. At s=(-sigma,-sigma), the " +
                    "weight is chi(sigma(j+k)); the selecting sign for a general s " +
                    "remains negative. The sum uses Mathlib character orthogonality."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("one-axis-obstruction"),
                DeclarationHandle.Create(Owner + ".one_axis_obstruction"),
                H("Either preserved coordinate excludes a nonzero diagonal target"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let sigma be nonzero in ZMod 3, so sigma is one or two. " +
                    "Choose either the magnetic or the electric coordinate, and let E " +
                    "be the projection onto its coordinate-zero subspace. For every " +
                    "bounded operator A satisfying A E=E A, the exact compressed " +
                    "operator P(-sigma,-sigma) A P(0,0) is zero. Both coordinates " +
                    "of the target are nonzero, whereas the joint vacuum lies in E. " +
                    "Thus a transfer that preserves the other coordinate misses this " +
                    "target regardless of what it does to the first coordinate."))),
                DescribeRole.Theorem),
            Paragraph(Text("The construction formalizes the specified spectral labels, cubic " +
                "twist and bounded shifts. It does not construct physical fields, " +
                "identify the original Q134 attachment, prove a source-to-output " +
                "intertwining, or evaluate an exterior-cap coefficient. Realizing the " +
                "inputs on that carrier is a separate obligation. The finite character " +
                "method is classical; no literature novelty is claimed.")))));
}
