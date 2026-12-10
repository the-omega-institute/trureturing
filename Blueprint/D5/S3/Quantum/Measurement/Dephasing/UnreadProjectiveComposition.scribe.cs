using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Dephasing;

internal sealed class UnreadProjectiveCompositionDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Composition of unread projective cuts",
        H("When two projective cuts have a single-cut readout"),
        Blocks(
            Paragraph(Text("An unread projective cut sums the compressions by its port projectors. "
                + "The coordinate and Walsh experiment and the classification are posed in "),
                Text("https://github.com/the-omega-institute/trureturing-requests/issues/1389.")),
            Entry("coordinate-cut", "The coordinate projectors preserve the diagonal", "coordinate_cut",
                Equal(Cut(Symbol("E"), Symbol("X")), Call("diag", Call("diagonalEntries", Symbol("X")))),
                "The i-th coordinate projector is the matrix unit Eᵢᵢ. A compression by it keeps only Xᵢᵢ "
                + "at position (i,i). Summing over i yields the diagonal of X."),
            Entry("flat-basis", "A flat basis gives the scalar channel and optimal Kraus count",
                "flat_channel_and_kraus",
                Implies(And(Call("positiveDimension", Symbol("d")), Call("flatUnitaryOfDimension", Symbol("W"), Symbol("d"))),
                    And(FlatChannel("F", Symbol("d")), Equal(Call("minimumKrausCount", Symbol("F")),
                        new Formula.Power(Symbol("d"), Num(2))))),
                "Let d be the positive dimension and let the unitary W have entry modulus squared 1/d. "
                + "The j-th projector is the ray of its j-th column. Take F to be that cut after the "
                + "coordinate cut. Each such projector compresses the remaining diagonal by tr(X)/d, "
                + "and the projectors sum to I. Applying F to matrix units gives the Choi matrix I/d "
                + "on the ordered pairs of coordinate labels. The d² branches indexed by (i,j) have "
                + "operators QⱼEᵢᵢ and give a Kraus expansion. The existing Choi formula for an arbitrary "
                + "finite Kraus representation is a sum of rank-at-most-one outer products of "
                + "vectorized operators. Its rank therefore forces at least d² operators."),
            Entry("walsh-eight", "The coordinate and eight-mode Walsh experiment", "walsh_eight_channel_and_choi",
                FlatChannel("WalshChannel", Num(8)),
                "The normalized Walsh entries have squared modulus 1/8. The resulting composition "
                + "has Choi rank 64. For Bᵢⱼ = QⱼEᵢᵢ, the trace of Bᵢⱼ†Bₖₗ is 1/8 "
                + "when (i,j) = (k,l) and zero otherwise. Summing the Walsh columns uses unitarity "
                + "and separates distinct columns. These inner products make all 64 branches nonzero."),
            Entry("flat-obstruction", "A flat composite in dimension above one cannot be a single cut",
                "flat_not_single_cut", null,
                "Every projective measurement has a nonzero port in positive dimension. A normalized "
                + "ray in that port is fixed by its unread cut. The flat composite sends that input "
                + "to I/d, of rank d, whereas the ray has rank one."),
            Entry("port-ray", "Pure rays within one port", "ray_of_port",
                PortRayFixation(),
                "Take v in the range of the selected port Rᵣ. Only Rᵣ must be a self-adjoint "
                + "idempotent. The hypothesis RⱼRᵣ = 0 for j ≠ r kills every other term on the left. "
                + "The selected term then reproduces the ray by self-adjointness and idempotence."),
            Entry("normalized-port-rays", "Fixed normalized rays force commutation",
                "commute_if_normalized_port_rays_fixed",
                Implies(And(Measurements(), And(Call("sumsToIdentity", Symbol("R")),
                    Call("fixesNormalizedPortRays", Symbol("Q"), Symbol("P"), Symbol("R")))), Commutation()),
                "The family R only needs to sum to the identity. Assume the composite fixes every "
                + "trace-one ray in each range of R. A nonzero vector in such a range can be rescaled "
                + "to trace one. Since the two unread maps are orthogonal projections in Hilbert–Schmidt "
                + "space, a matrix fixed by their product is fixed by each projection. Each Pᵢ and Qⱼ "
                + "then preserves the line of the original vector. Their products agree on these "
                + "lines and hence on all vectors by the sum of R."),
            Entry("classification", "Single-cut realizability", "single_cut_iff",
                Implies(Measurements(), Iff(Call("existsRealizingCutOnDensityStates", Symbol("P"), Symbol("Q")), Commutation())),
                "A realizing cut fixes the normalized rays of its own port ranges. The preceding "
                + "criterion gives pairwise commutation. Conversely, the products PᵢQⱼ of commuting "
                + "projectors form a complete measurement and give the same unread map."),
            Entry("canonical-channel", "Equality of canonical quantum channels", "single_quantum_channel_iff",
                Implies(Measurements(), Iff(Call("existsRealizingQuantumChannel", Symbol("P"), Symbol("Q")), Commutation())),
                "The complete port family supplies finite Kraus operators for a completely positive "
                + "trace-preserving map. Its action is the same sum of compressions on every matrix. "
                + "Equality of these canonical channels gives equality on density states. Commuting "
                + "projectors supply the realizing channel through their product family."),
            Entry("joint-measurement", "The nonzero product ports", "nonzero_joint_realizes", null,
                "Zero products contribute nothing to completeness or to the unread map. The "
                + "restriction to the nonzero products is still a complete projective measurement."),
            Entry("ports-unique", "Classification of a fixed realizing measurement", "every_realizing_port",
                Implies(And(Measurements(), Call("projectiveMeasurement", Symbol("R"))),
                    Iff(Call("realizesOnDensityStates", Symbol("R"), Symbol("P"), Symbol("Q")),
                        And(Commutation(), Call("matchingNonzeroPorts", Symbol("R"), Symbol("P"), Symbol("Q"))))),
                "A fixed projective family R realizes the composition exactly when P and Q commute "
                + "and the nonzero ports of R correspond bijectively to the nonzero products PᵢQⱼ, "
                + "with equality of matched projectors. On the range of one family’s port, each "
                + "projector of the other family sends every vector to a scalar multiple of itself. "
                + "Linearity makes the scalar constant across that range, and idempotence gives zero "
                + "or one. Applying the argument in both directions gives the matching. In the reverse "
                + "direction the matching reindexes the sum of compressions and zero ports drop out.")),
            [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Quantum/Foundation/FiniteKrausRepresentation"))]));

    private static DocumentBlock Entry(string id, string title, string name, Formula? statement, string detail) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name),
            H(title), statement is null ? StatementSource.WithoutFormula() : StatementSource.FromAuthor(Disp(statement)),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(detail))), DescribeRole.Theorem);

    private static Formula Symbol(string name) => DefinitionDsl.Id(name);
    private static Formula Cut(Formula ports, Formula input) => Call("unread", ports, input);
    private static Formula Iff(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula And(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);

    private static Formula Measurements() =>
        And(Call("projectiveMeasurement", Symbol("P")), Call("projectiveMeasurement", Symbol("Q")));

    private static Formula PortRayFixation()
    {
        var port = Call("R", Symbol("r"));
        var ray = Call("ray", Call("applyToVector", port, Symbol("w")));
        var premise = And(Call("selfAdjoint", port),
            And(Equal(Multiply(port, port), port), Call("otherPortsLeftAnnihilate", Symbol("R"), Symbol("r"))));
        return Implies(premise, Equal(Cut(Symbol("R"), ray), ray));
    }

    private static Formula Commutation()
    {
        var p = Call("P", Symbol("i"));
        var q = Call("Q", Symbol("j"));
        var equality = Equal(Multiply(p, q), Multiply(q, p));
        var allJ = new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("j"), Symbol("J"), equality);
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("i"), Symbol("I"), allJ);
    }

    private static Formula FlatChannel(string channel, Formula dimension)
    {
        var f = Symbol(channel);
        var x = Symbol("X");
        var identity = Symbol("I");
        var scale = new Formula.Fraction(Num(1), dimension);
        var choi = Call("Choi", f);
        var action = Equal(Call(channel, x), Multiply(new Formula.Fraction(Call("tr", x), dimension), identity));
        var allInputs = new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("X"),
            Call("squareMatrices", dimension), action);
        return And(allInputs, And(Equal(choi, Multiply(scale, identity)),
            Equal(Call("rank", choi), new Formula.Power(dimension, Num(2)))));
    }
}
