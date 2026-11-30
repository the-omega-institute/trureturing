using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Robin.PriceRecord;

internal sealed class LogarithmicLayerRigidityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Shrinking prime windows and rounded finite exchanges give uniform logarithmic layer rigidity.",
        H("Logarithmic Layer Rigidity for Actual Predecessor Records"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("logarithmiclayerrigidity-record-ratio-limit"),
                DeclarationHandle.Create("D5/S3/Arith/Robin/PriceRecord/LogarithmicLayerRigidity.record_ratio_limit"),
                H("The full-record layer ratio on an arbitrary filter"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any index type and filter, m>=2, positive original prices and the full strict predecessor record at each index, P=largestPrime(m) tending to infinity implies layerPrime(m,j)^j/P tends to j for every fixed j>=2. The uniform coarse and higher-layer geometry use this same-integer ratio."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("logarithmiclayerrigidity-coarse-scale-limits"),
                DeclarationHandle.Create("D5/S3/Arith/Robin/PriceRecord/LogarithmicLayerRigidity.coarse_scale_limits"),
                H("Scale separation from a layer-power ratio"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On any filter, a nonnegative Q and P tending to infinity with Q^j/P tending to j for j>=2 imply Q tends to infinity, log(Q)/log(P) tends to 1/j and Q/P tends to zero. The original-record geometry uses all three conclusions before choosing actual prime pools."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("theta-error-eight-logarithmic-pnt"),
                DeclarationHandle.Create(
                    "D5/S3/Arith/Robin/PriceRecord/LogarithmicLayerRigidity.theta_error_eight"),
                H("The theta error with eight logarithmic savings"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The difference theta(t)-t is o(t/log(t)^8) as the real variable t tends "
                    + "to infinity. The medium prime number theorem controls psi(t)-t, "
                    + "and the established square-root bound for psi(t)-theta(t) transfers "
                    + "that control to theta. Both error terms vanish at this logarithmic scale. "
                    + "This existing PNT consequence supplies shrinking prime windows and "
                    + "the uniform finite logarithmic prime-square refinements. No RH "
                    + "hypothesis or novelty claim is involved."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("logarithmic-layer-shrinking-prime-windows"),
                DeclarationHandle.Create(
                    "D5/S3/Arith/Robin/PriceRecord/LogarithmicLayerRigidity.shrinking_prime_windows"),
                H("Growing prime capacity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For each fixed C>0 there is T>1 such that every real x>=T and every "
                            + "natural N<=ceil(C*log(x)^3) admit exactly N distinct primes in "
                            + "each interval (x*(1-1/log(x)^3),x] and "
                            + "(x,x*(1+1/log(x)^3)]. The threshold precedes x and N.")),
                    Paragraph(Text(
                        "The unconditional MediumPNT remainder is x*exp(-c*log(x)^(1/10)) "
                            + "for some c>0. Together with the existing psi-theta square-root "
                            + "error it gives theta(x)-x=o(x/log(x)^8). On [x/2,2*x], the "
                            + "endpoint errors are at most 512*x/log(x)^8 each. The theta "
                            + "increment in either window is at least x/(2*log(x)^3), while "
                            + "each prime contributes at most 2*log(x). Thus at least "
                            + "x/(4*log(x)^4) actual primes are available. This eventually "
                            + "exceeds the requested rounded cubic logarithmic cardinality."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("price-record-logarithmic-layer-rigidity"),
                DeclarationHandle.Create(
                    "D5/S3/Arith/Robin/PriceRecord/LogarithmicLayerRigidity.price_record_logarithmic_layer_rigidity"),
                H("Uniform second-order law"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For each fixed j>=2 and epsilon>0 there is T>1 such that every "
                            + "m>=2, every lambda>0 and every literal strict full predecessor "
                            + "record of goldenResourceObjective(lambda,.) with "
                            + "P=largestPrime(m)>=T satisfy "
                            + "abs(log(P)*(Q^j/(j*P)-1)+log(j))<epsilon, where "
                            + "Q=layerPrime(m,j). This is the same actual record integer; "
                            + "no maximizing inventory, marginal equality or RH assumption "
                            + "is substituted.")),
                    Paragraph(Text(
                        "The existing first-order rigidity supplies coarse confinement, "
                            + "log(Q)/log(P) tending to 1/j and Q/P tending to zero, "
                            + "uniformly on the full record family. Set L=log(P), H=log(Q), "
                            + "r=ceil(L^3), V=P*(1-1/L^3), Y=P*(1+1/L^3), "
                            + "X=Q*(1-1/H^3), and W=Q*(1+1/H^3). The windows at Q "
                            + "and P retain their own widths. In particular, primes in "
                            + "the Q-window are never placed in a narrower P-scaled window.")),
                    Paragraph(Text(
                        "Take s=ceil(r*log(V)/log(W))-1 and "
                            + "t=floor(r*log(Y)/log(X))+1. These choices enforce the strict "
                            + "budgets s*log(W)<r*log(V) and r*log(Y)<t*log(X), even at "
                            + "integral endpoints. Their normalized count errors tend to "
                            + "zero after multiplication by L: rounding contributes a "
                            + "bounded error times L/r, and the endpoint-log terms reduce "
                            + "to vanishing log(1+delta) or log(1-delta). Both s/H^3 "
                            + "and t/H^3 tend to j^4. Taking C=j^4+2 in the capacity "
                            + "theorem therefore supplies all four finite prime blocks.")),
                    Paragraph(Text(
                        "For the lower exchange delete r primes below P and insert s "
                            + "primes above Q; for the upper exchange delete t primes below "
                            + "Q and insert r primes above P. Coarse separation makes the "
                            + "lower blocks disjoint; Q<=P makes the upper blocks disjoint. "
                            + "Initial prime support supplies the donors. Antitone "
                            + "valuations give valuation>=j below Q, and the definition of "
                            + "layerPrime gives valuation<j above Q. Valuation excess is "
                            + "retained throughout. Each exchange has product(U)<product(D) "
                            + "and uses the original signed exchange certificate for the "
                            + "positive predecessor (m/product(D))*product(U)<m. Its "
                            + "positive-price term has the improving sign.")),
                    Paragraph(Text(
                        "The original gain bounds squeeze B=Q^j*H/(P*L) between the "
                            + "two rounded count ratios times explicit window and reciprocal "
                            + "gain factors. Each factor tends to one with L times its "
                            + "difference from one tending to zero; the finite products "
                            + "and inverses preserve this property. Hence L*(B-1) tends "
                            + "to zero. With R=Q^j/(j*P), the exact identity "
                            + "L*(R-1)+log(j)=L*(B-1)-(R-1)*log(j)-R*log(R) "
                            + "and the existing R->1 give the stated law. The threshold "
                            + "is chosen before all m and lambda, preserving every literal "
                            + "predecessor comparison.")),
                    Paragraph(Text(
                        "This result is a layer law. The signed Robin budget for the same original integer remains open in this route. The frozen theorem D5/S3/Zeros/GRH.riemannHypothesis supplies the premise of D5/S3/Arith/Robin/PriceRecord/Effective/RobinEffectiveLargeBand.effective_robin_of_rh, giving strict Robin for every integer greater than 5040. No claim of "
                            + "literature novelty is made."))),
                DescribeRole.Theorem))));
}
