// Negative control: credit-based sender. The flag `can` caches credits != 0, so the
// invariant that matters relates control to the W-bit counter, which the control
// projection cannot see.
module credit #(parameter N = 3, W = 8, BUG = 0) (input clk, want, ret);
  reg [N-1:0] fsm;          // one-hot ring; sends are attempted in slot 0
  reg can;
  reg [W-1:0] credits;
  initial begin fsm = 1; can = 1; credits = 2; end
  wire send = fsm[0] && want && can;
  wire give = ret && credits != {W{1'b1}};
  wire [W-1:0] next = credits + give - send;
  always @(posedge clk) begin
    fsm <= {fsm[N-2:0], fsm[N-1]};
    credits <= next;
    if (send || give) can <= BUG != 0 ? credits != 0 : next != 0;   // BUG: one cycle stale
  end
  always @* assert (!send || credits != 0);
endmodule
