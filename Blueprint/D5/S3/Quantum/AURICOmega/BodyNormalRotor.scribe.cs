using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class BodyNormalRotorDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/BodyNormalRotor";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact bilateral rotor numerators for the registered normal connection.",
        H("Rational bilateral transport of normal and tangent data"),
        Blocks(
            Describe.Lean(DescribeId.Create("body-normal-rotor-factor-norms"),
                DeclarationHandle.Create($"{Module}.rotor_factor_norms"),
                H("The two bilateral factors have identical exact squared norm"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For integer normal numerators n,p, put s=n·n. "
                    + "The factors A=s+p conjugate(n), B=s+conjugate(n)p both have squared norm "
                    + "D=s(s+2 n·p+p·p). The normalized map is defined when D is nonzero."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("body-normal-rotor-dot"),
                DeclarationHandle.Create($"{Module}.rotor_dot"),
                H("The bilateral numerator multiplies every dot product by D squared"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The raw map is q ↦ A q B. Its dot product identity follows "
                    + "from the pinned left and right Hamilton quaternion similarity identities and the exact common factor norm."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("body-normal-rotor-defect"),
                DeclarationHandle.Create($"{Module}.rotor_normal_defect"),
                H("The exact normal registration defect for unequal squared norms"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The raw normal image A n B equals D p plus "
                    + "(n·n)((n·n)−(p·p))(n+p). The formula is valid for arbitrary integer normal numerators."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("body-normal-rotor-register"),
                DeclarationHandle.Create($"{Module}.rotor_normal"),
                H("Equal-length normal numerators register exactly"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If n·n=p·p then A n B=D p, giving exact endpoint registration "
                    + "after dividing by the nonzero real denominator."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("body-normal-rotor-tangent-dot"),
                DeclarationHandle.Create($"{Module}.rotor_tangent_dot"),
                H("Equal-length normal registration transports the tangent hyperplane"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Under equal squared norms and D≠0, the exact dot of p with the raw image "
                    + "A q B is D(n·q). Thus every registered tangent vector with n·q=0 maps to a vector orthogonal to p."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("body-normal-rotor-reflection"),
                DeclarationHandle.Create($"{Module}.rotor_reflection"),
                H("Ambient past–future reflection intertwines the bilateral numerator"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The ambient linear reflection is q ↦ −conjugate(q). "
                    + "Simultaneously reflecting both registered normals exchanges and conjugates the rotor factors, "
                    + "so the reflected input has exactly the reflected output."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("body-normal-rotor-reflection-denominator"),
                DeclarationHandle.Create($"{Module}.rotor_reflection_denominator"),
                H("Reflection preserves the same exact denominator"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The common squared norm D is invariant under simultaneous ambient reflection "
                    + "of the normal numerators, giving the same normalization for both reflected paths."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("body-normal-right-join"),
                DeclarationHandle.Create($"{Module}.normal_right_join_iff"),
                H("Orthogonal projected normals give the exact endpoint overlap product"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For s=b·b nonzero, the homogeneous tangent projections of a,c "
                    + "at b are orthogonal exactly when s(a·c)=(a·b)(b·c). "
                    + "For equal-norm normal numerators and acute dot products this is the exact additive normal log-overlap clock."))),
                DescribeRole.Theorem)
        )));
}
