using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Gauge;

internal sealed class ConstantSU2PlaquetteDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Gauge/ConstantSU2Plaquette";
    private const string Pulse = "D5/S3/Quantum/Dynamics/TwoPulseOrder";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Recovery from three constant SU(2) plaquettes",
        H("Constant SU(2) plaquette readouts"),
        Blocks(
            Paragraph(Text("Let A and B be the positive-edge transports with pure unit quaternion axes u, v "
                + "and quaternion angles a, b. With these edges the oriented rotor is B⁻¹A⁻¹BA. "
                + "It is the inverse of the relative lift for pulse areas 2a, 2b because unit-quaternion "
                + "inversion is conjugation. The two pulse norms and the scalar of the relative lift "
                + "are given by "), Ref(Pulse + ".pulse_unit"), Text(" and "),
                Ref(Pulse + ".order_geometry"), Text(".")),
            Paragraph(Text("Conjugation fixes the scalar part. Writing κ = 1 − (u · v)², "
                + "the normalized trace deficit is 2κ sin²(a) sin²(b). Halving each edge in turn gives "
                + "the ordered triple (R, P, Q) of full, first-edge-halved and second-edge-halved deficits. "
                + "The halved edges use a/2 or b/2 because the coefficients are constant.")),
            Describe.Lean(
                DescribeId.Create("constant-su2-plaquette-inverse"),
                DeclarationHandle.Create(Module + ".inverse_readings"),
                H("Joint inverse on positive angles"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For 0 < a, b < π and κ > 0, set x = R/(2P) − 1, "
                    + "y = R/(2Q) − 1 and D = 2(1 − x²)(1 − y²). The double-angle identity gives "
                    + "x = cos a and y = cos b. Dividing R by D gives κ. On this angle interval the "
                    + "principal arccos recovers a and b in order."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("constant-su2-plaquette-positive-image"),
                DeclarationHandle.Create(Module + ".positive_image"),
                H("Exact positive image"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A real triple arises on the positive branch exactly when R, P and Q "
                    + "are positive, −1 < x, y < 1, and R ≤ D. The reverse direction uses principal arccos "
                    + "for the two angles and the pure unit axes i and √(1 − κ)i + √κ j for κ = R/D. "
                    + "Substitution reproduces each coordinate."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("constant-su2-plaquette-blind-locus"),
                DeclarationHandle.Create(Module + ".blind_iff"),
                H("Blind locus"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For both angles in [0, π/2], all three deficits vanish exactly "
                    + "when a = 0, b = 0, or κ = 0."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("constant-su2-plaquette-short-image"),
                DeclarationHandle.Create(Module + ".short_image"),
                H("Exact short-branch image"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For both angles in [0, π/2], the feasible triples are zero and "
                    + "the triples in the positive image satisfying x ≥ 0 and y ≥ 0."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("constant-su2-plaquette-omission-collisions"),
                DeclarationHandle.Create(Module + ".omission_collisions"),
                H("Every pair of readings has a collision"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("All examples lie in the positive short-branch image. Omitting R "
                    + "identifies (1/2, 1/4, 1/4) with (3/4, 1/4, 1/4). Omitting P identifies "
                    + "(1, 1/2, 1/2) with (1, 1/3, 1/2). Omitting Q identifies (1, 1/2, 1/2) with "
                    + "(1, 1/2, 1/3). Each pair differs in the omitted reading."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("constant-su2-plaquette-stability"),
                DeclarationHandle.Create(Module + ".inverse_stable"),
                H("Conditional stability of the joint inverse"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take two feasible positive short-branch triples with full deficits "
                    + "at least ρ > 0 and let ε be the largest absolute coordinate difference. The errors "
                    + "in x and y are each at most (10/ρ)ε, and the error in κ is at most "
                    + "(1/ρ + 40/ρ²)ε. Subtracting the two equations for 2P(1 + x) and then those for "
                    + "2Q(1 + y) bounds the cosine errors. The sum of absolute partial derivatives of D "
                    + "on the unit square is at most four. This bounds the change in the denominator, "
                    + "and R ≤ D ensures each recovered κ is at most one."))),
                DescribeRole.Theorem)),
        edges: [DocumentEdge.Dependency.Create(GidRef.Create(Pulse))]));
}
