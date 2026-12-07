using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumChannels.ContractionGeometry;

internal sealed class AmplitudeDampingDistanceIntervalDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/QuantumChannels/ContractionGeometry/AmplitudeDampingDistanceInterval.";
    private static readonly LibraryNoteRef Energy =
        LibraryNoteRef.Create("D5/L/HilbertOperators/huberkoenigtomamichel2020dobrushin");
    private static readonly LibraryNoteRef Equator =
        LibraryNoteRef.Create("D5/L/HilbertOperators/oleyniketal2024signalstates");

    private static Formula A => F.Id("a");
    private static Formula C => F.Id("c");
    private static Formula Input => F.Id("d");
    private static Formula Output => F.Id("D");
    private static Formula Tilt => F.Id("t");
    private static Formula R => F.Id("r");
    private static Formula S => F.Id("s");
    private static Formula Apply(Formula name, params Formula[] args) =>
        Seq(name, Open, Seq(args), Close);
    private static Formula Distance(Formula r, Formula s) => Apply(Delta, r, Comma, s);
    private static Formula Image(Formula r) => Apply(Seq(F.Id("F"), Underscore, A), r);
    private static Formula ImageDistance => Distance(Image(R), Image(S));
    private static Formula Axial => Apply(F.Id("t"), R, Comma, S);
    private static Formula Limit => Apply(F.Id("T"), Input, Comma, C);
    private static Formula Value(Formula t) => Apply(F.Id("Q"), A, Comma, Input, Comma, t);
    private static Formula Upper => Seq(Sqrt, Grp(A), Input);
    private static Formula Square(Formula x) => Seq(x, Caret, D(2));
    private static Formula And(Formula x, Formula y) => Seq(x, Sp, Land, Sp, y);
    private static Formula IfAndOnlyIf(Formula x, Formula y) => Seq(Open, x, Sp, Iff, Sp, y, Close);
    private static Formula Excitation => Apply(F.Id("E"), R, Comma, S);
    private static Formula Cap => Seq(F.Id("E"), Underscore, Grp(Mathrm, Grp(F.Id("cap"))));
    private static Formula MidpointHeight => Seq(F.Id("m"), Underscore, F.Id("z"));
    private static Formula Prepared => And(Seq(Distance(R, S), Eq, Input),
        Seq(Excitation, Sp, Leq, Sp, Cap));
    private static Formula Feasible => And(Seq(D(0), Sp, Leq, Sp, Input),
        Seq(Square(Input), Plus, Square(C), Sp, Leq, Sp, D(1)));
    private static Formula ForPair => Seq(Forall, Sp, R, Comma, S, Comma, Sp);
    private static Formula PairExists(Formula body) =>
        Seq(Open, Exists, Sp, R, Comma, S, Comma, Sp, Open, And(Prepared, body), Close, Close);
    private static Formula InRetention(Formula body) =>
        Seq(D(0), Sp, Leq, Sp, A, Sp, Leq, Sp, D(1), Sp, Rightarrow, Sp, body);
    private static Formula Joint => InRetention(Seq(D(0), Sp, Leq, Sp, C, Sp, Rightarrow, Sp,
        IfAndOnlyIf(PairExists(And(Seq(Axial, Eq, Tilt), Seq(ImageDistance, Eq, Output))),
            And(Feasible, And(Seq(D(0), Sp, Leq, Sp, Tilt, Sp, Leq, Sp, Limit), Seq(Output, Eq, Value(Tilt)))))));
    private static Formula Interval => InRetention(Seq(D(0), Sp, Leq, Sp, C, Sp, Rightarrow, Sp,
        And(IfAndOnlyIf(PairExists(Seq(ImageDistance, Eq, Output)),
            And(Feasible, Seq(Value(Limit), Sp, Leq, Sp, Output, Sp, Leq, Sp, Upper))),
            Seq(Open, D(0), Sp, Lt, Sp, A, Sp, Lt, Sp, D(1), Sp, Rightarrow, Sp, ForPair,
                Prepared, Sp, Rightarrow, Sp,
                And(IfAndOnlyIf(Seq(ImageDistance, Eq, Value(Limit)), Seq(Axial, Eq, Limit)),
                    IfAndOnlyIf(Seq(ImageDistance, Eq, Upper), Seq(Axial, Eq, D(0)))), Close))));
    private static Formula DistanceLaw => InRetention(Seq(ForPair, ImageDistance, Eq,
        Apply(F.Id("Q"), A, Comma, Distance(R, S), Comma, Axial)));

    private static DocumentBlock Theorem(string id, string declaration, string title, Formula formula,
        AssessedProvenance provenance, params DocumentBlock[] content) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.FromAuthor(Disp(formula)), provenance, Blocks(content), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact output trace distances for physical amplitude damping at fixed input trace "
            + "distance and bounded pair-average excitation.",
        H("Amplitude Damping at Fixed Distance and Pair-Average Excitation"),
        Blocks(
            Theorem("trace-distance-damped-state", "traceDistance_dampedState",
                "Trace distance of the affine Bloch images", DistanceLaw, AssessedProvenance.FromRepo(),
                Paragraph(Text("The pair variables range over qubit density states. Delta denotes "
                    + "finite trace distance, t denotes the absolute axial half-chord, and Q is the square root of "
                    + "a times d squared minus a times one minus a times t squared.")),
                Paragraph(Text("The book's affine map retains the two transverse coordinates by "
                    + "the square root of the retention parameter and its axial coordinate by "
                    + "the retention parameter. The affine shift cancels in the half-difference. "
                    + "The north-pole ball criterion supplies physical output states. The "
                    + "traceless Bloch trace-norm identity computes their finite trace distance."))),
            Theorem("amplitude-damping-chord-iff", "amplitude_damping_chord_iff",
                "Joint feasibility and attainment of the axial half-chord and output distance", Joint,
                AssessedProvenance.FromRepo(),
                Paragraph(Text("The actual pair-average excited-state population is "),
                    Math(Seq(Excitation, Eq, Frac, Grp(D(1), Minus, MidpointHeight), Grp(D(2)))),
                    Text(", where "), Math(MidpointHeight), Text(" is the height of the Bloch midpoint. The given budget "),
                    Math(Cap), Text(" sets "), Math(Seq(C, Eq, D(1), Minus, D(2), Cap)),
                    Text(". The preparation condition "),
                    Math(IfAndOnlyIf(Seq(Excitation, Sp, Leq, Sp, Cap), Seq(C, Sp, Leq, Sp, MidpointHeight))),
                    Text(" applies to the pair. Averaging the two squared endpoint radii gives "
                    + "the preparation region. Every axial magnitude from zero to the piecewise "
                    + "limit is realized. The limit is d for c at most one minus d, "
                    + "one minus c for the remaining c at most one minus d squared, "
                    + "and d times the square root of one minus the ratio of c squared to "
                    + "one minus d squared above that.")),
                Paragraph(Text("For low tilt the perpendicular midpoint on the intersection of "
                    + "the two endpoint spheres attains the maximal midpoint height. A "
                    + "nonnegative weighted combination of the endpoint ball inequalities "
                    + "and the squared distance from this midpoint certifies that bound. For "
                    + "high tilt the upper endpoint lies at the north pole. Coincident "
                    + "and antipodal input states are included."))),
            Theorem("amplitude-damping-distance-interval", "amplitude_damping_distance_interval",
                "Sharp pair-average lower boundary and full interval attainment", Interval,
                AssessedProvenance.FromRepo(Energy, Equator),
                Paragraph(Text("The sharp lower boundary uses the maximal axial half-chord. "
                    + "The upper boundary uses a horizontal half-chord. With partial damping "
                    + "these are the exact equality conditions, and inversion of the squared "
                    + "distance gives a physical pair for every intermediate distance. "
                    + "At zero retention the output distance is zero, and at unit retention "
                    + "it is the input distance.")),
                Paragraph(Text("Huber, König, and Tomamichel, Sections 4.2 and 4.3, impose "
                    + "individual energy caps and maximize output distinguishability under an "
                    + "input-distance upper bound. Oleynik et al., Sections IV-A and V-A, "
                    + "identify the unconstrained equatorial optimum. The pair-average lower "
                    + "boundary and full attainment here concern a fixed input distance."))))));
}
