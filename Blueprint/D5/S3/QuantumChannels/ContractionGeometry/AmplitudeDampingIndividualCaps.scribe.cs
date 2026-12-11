using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumChannels.ContractionGeometry;

internal sealed class AmplitudeDampingIndividualCapsDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/QuantumChannels/ContractionGeometry/AmplitudeDampingIndividualCaps.";
    private static readonly LibraryNoteRef Energy =
        LibraryNoteRef.Create("D5/L/HilbertOperators/huberkoenigtomamichel2020dobrushin");
    private static readonly LibraryNoteRef Equator =
        LibraryNoteRef.Create("D5/L/HilbertOperators/oleyniketal2024signalstates");

    private static Formula A => F.Id("a");
    private static Formula Floor(byte i) => Seq(F.Id("c"), Underscore, D(i));
    private static Formula Input => F.Id("d");
    private static Formula Tilt => F.Id("t");
    private static Formula Out => F.Id("D");
    private static Formula R => F.Id("r");
    private static Formula S => F.Id("s");
    private static Formula Q => F.Id("q");
    private static Formula Mid => F.Id("C");
    private static Formula Low => F.Id("L");
    private static Formula High => F.Id("U");
    private static Formula Value(Formula t) => Apply(F.Id("Q"), A, Comma, Input, Comma, t);
    private static Formula Apply(Formula name, params Formula[] args) =>
        Seq(name, Open, Seq(args), Close);
    private static Formula Sq(Formula x) => Seq(x, Caret, D(2));
    private static Formula And(Formula x, Formula y) => Seq(x, Sp, Land, Sp, y);
    private static Formula Both(Formula x, Formula y) => Seq(Open, x, Sp, Iff, Sp, y, Close);
    private static Formula Arrow(Formula x, Formula y) => Seq(Open, x, Sp, Rightarrow, Sp, y, Close);
    private static Formula OnDomain(Formula conclusion, bool boundedFloors)
    {
        Formula FloorRange(byte i) => boundedFloors
            ? Seq(D(0), Sp, Leq, Sp, Floor(i), Sp, Leq, Sp, D(1))
            : Seq(D(0), Sp, Leq, Sp, Floor(i));
        var retention = Seq(D(0), Sp, Leq, Sp, A, Sp, Leq, Sp, D(1));
        return Seq(Open, And(retention, And(FloorRange(1), FloorRange(2))), Close,
            Sp, Rightarrow, Sp, Open, conclusion, Close);
    }
    private static Formula Dist(Formula r, Formula s) => Apply(Delta, r, Comma, s);
    private static Formula Image(Formula r) => Apply(Seq(F.Id("F"), Underscore, A), r);
    private static Formula ActualOutput => Dist(Image(R), Image(S));
    private static Formula ActualTilt => Apply(F.Id("t"), R, Comma, S);
    private static Formula Prepared => And(Seq(Dist(R, S), Eq, Input),
        Apply(F.Id("P"), R, Comma, S));
    private static Formula ExistsPair(Formula body) =>
        Seq(Open, Exists, Sp, R, Comma, S, Comma, Sp, And(Prepared, body), Close);
    private static Formula JointPair => ExistsPair(
        And(Seq(ActualTilt, Eq, Tilt), Seq(ActualOutput, Eq, Out)));
    private static Formula GraphValue => Seq(Out, Eq, Value(Tilt));
    private static Formula Feasible => Apply(F.Id("Feasible"), Input);
    private static Formula Midpoint => Both(JointPair,
        And(Seq(D(0), Sp, Leq, Sp, Input, Sp, Leq, Sp, D(1)), And(Seq(D(0), Sp, Leq, Sp, Tilt, Sp, Leq, Sp, Input),
            And(Seq(Mid, Sp, Leq, Sp, D(1), Minus, Tilt), And(
                Arrow(Seq(Tilt, Sp, Leq, Sp, Q), Seq(Q, Sq(Mid), Leq,
                    Open, D(1), Minus, Q, Close, Open, Q, Minus, Sq(Tilt), Close)),
                GraphValue)))));
    private static Formula Graph => Both(JointPair,
        And(Feasible, And(Seq(Low, Sp, Leq, Sp, Tilt, Sp, Leq, Sp, High), GraphValue)));
    private static Formula Endpoints => And(
        Arrow(Seq(D(0), Sp, Lt, Sp, A, Sp, Lt, Sp, D(1)), And(
            Both(Seq(ActualOutput, Eq, Value(High)), Seq(ActualTilt, Eq, High)),
            Both(Seq(ActualOutput, Eq, Value(Low)), Seq(ActualTilt, Eq, Low)))),
        And(Arrow(Seq(A, Eq, D(0)), Seq(ActualOutput, Eq, D(0))),
            Arrow(Seq(A, Eq, D(1)), Seq(ActualOutput, Eq, Input))));
    private static Formula Interval => And(
        Both(ExistsPair(Seq(ActualOutput, Eq, Out)),
            And(Feasible, Seq(Value(High), Sp, Leq, Sp, Out, Sp, Leq, Sp, Value(Low)))),
        Seq(Open, Forall, Sp, R, Comma, S, Comma, Sp, Arrow(Prepared, Endpoints), Close));

    private static DocumentBlock Theorem(string id, string declaration, string title,
        Formula formula, AssessedProvenance provenance, params DocumentBlock[] content) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.FromAuthor(Disp(formula)), provenance, Blocks(content), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact amplitude-damping distances under separate excitation caps on two qubit preparations.",
        H("Amplitude Damping under Individual Excitation Caps"),
        Blocks(
            Theorem("amplitude-damping-individual-joint-iff", "amplitude_damping_individual_joint_iff",
                "Joint attainment by a midpoint floor depending on the axial tilt",
                OnDomain(Midpoint, boundedFloors: false),
                AssessedProvenance.FromRepo(),
                Paragraph(Text("In the amplitude-damping model of Quantum Geometry Section 4.2.2, "
                    + "an excitation population at most half of one minus the preparation floor "
                    + "is equivalent to a Bloch height at least that floor. P denotes the two "
                    + "individual population inequalities, and r and s range over qubit density "
                    + "states. Delta denotes trace distance. The map F sub a is amplitude damping "
                    + "with retention a between zero and one, and Q is its chord-output function. "
                    + "The trace-one relation "
                    + "makes the absolute population difference equal to the axial half-chord t. "
                    + "Assign the higher state to the stricter floor h and the lower state to the "
                    + "other floor b. The midpoint floor C is the larger of h minus t and "
                    + "b plus t, and q is d squared. Realizing this midpoint floor via the pair-average chord theorem "
                    + "supplies a pair, which can be swapped to recover the given labels.")),
                Paragraph(Text("The midpoint cannot exceed one minus t. Up to tilt d squared "
                    + "the perpendicular slice of the lens gives an additional squared inequality. "
                    + "At tilt d squared and positive input distance the two bounds coincide. "
                    + "At zero input distance the tilt is zero, the squared inequality reads "
                    + "zero at most zero, and the remaining cap is C at most one. The squared "
                    + "form also applies at unit input distance without division."))),
            Theorem("amplitude-damping-individual-chord-iff", "amplitude_damping_individual_chord_iff",
                "Feasibility and the full closed-form tilt and distance graph",
                OnDomain(Graph, boundedFloors: true),
                AssessedProvenance.FromRepo(),
                Paragraph(Text("Both preparation floors are between zero and one. "
                    + "Write q for d squared and R(x) for the transverse slice radius "
                    + "at height x, the square root of one minus x squared. The distance is "
                    + "feasible exactly when it is nonnegative and twice q is at most one minus "
                    + "the product of the floors plus the product of their slice radii. Set "
                    + "B equal to d times R(d). The lower tilt is the maximum of zero and "
                    + "q times h minus B times R(h). When b plus twice q is at most one, "
                    + "the upper tilt is the smaller of d and half of one minus b. Otherwise "
                    + "it is B times R(b) minus q times b. Completing the square gives the "
                    + "radical endpoints on the low-tilt branch. Comparing the endpoints "
                    + "gives the radical feasibility inequality.")),
                Paragraph(Text("The distance criterion also has a direct geometric proof. "
                    + "At fixed heights, opposite transverse radii maximize the separation. "
                    + "The two polar angles lie between zero and a right angle, so the "
                    + "separation increases with their sum and is largest at the two floor "
                    + "heights. Moving both extremizing states toward the north pole by "
                    + "the same fraction stays within their caps and realizes every "
                    + "shorter distance.")),
                Paragraph(Text("At zero input distance the two tilts coincide at zero. "
                    + "At unit input distance both floors must vanish and only zero tilt occurs. "
                    + "With equal floors the lower tilt is zero whenever feasible. If either "
                    + "floor is one, its state is the north pole and the lower tilt equals q. "
                    + "The other state can be mixed. For floors one and zero at input distance "
                    + "one half, the north pole paired with the origin gives tilt one half. "
                    + "Paired with the unit vector with coordinates minus square root of three "
                    + "over two, zero, and one half, it gives tilt one quarter."))),
            Theorem("amplitude-damping-individual-distance-interval",
                "amplitude_damping_individual_distance_interval",
                "Sharp output interval and exact equality cases", OnDomain(Interval, boundedFloors: true),
                AssessedProvenance.FromRepo(Energy, Equator),
                Paragraph(Text("The affine damping law is continuous and decreases with the "
                    + "absolute axial tilt. Partial damping makes the decrease strict, so the "
                    + "largest tilt gives exactly the smallest distance and the smallest tilt "
                    + "gives exactly the largest distance. Full damping gives zero distance "
                    + "and unit retention gives the input distance. At half retention the "
                    + "north-pole example has output interval from one quarter to the square "
                    + "root of seven over eight.")),
                Paragraph(Text("Huber, König, and Tomamichel optimize under an input-distance "
                    + "upper bound and individual energy caps. Oleynik et al. identify the "
                    + "unconstrained equatorial optimum. The fixed-distance graph here also "
                    + "classifies the least distinguishable pairs and all intermediate values."))))));
}
